"""Replays real input histories against official decision tables and compares cache policies.

Cases
  fdic08   bank capital ratios 2008-2011 (quarterly), pre-2015 PCA categories, 3 inputs
  fdic24   bank capital ratios 2024-2026 (quarterly), current PCA categories, 4 inputs
  beijing  air quality 2013-2017 (hourly, 12 stations), US AQI categories, 6 inputs
At every time step one decision is requested for every entity.  Drift envelopes are learned on the
first part of the period and all policies are compared on the rest.
"""
import bisect
import collections
import csv
import io
import json
import random
import sys
import zipfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from core import Numeric, Rule, Table, atoms_of, compile_table, popcount

DATA = Path(__file__).parent / "data"


# ------------------------------------------------------------------ tables
def at_least(d, v):
    return d.interval(v, float("inf"))


def below(d, v):
    return d.interval(-float("inf"), v, hi_open=True)


def pca(cuts):
    """cuts: rows (well, adequate, significantly under) of thresholds, one per ratio."""
    n = len(cuts[0])
    doms = [Numeric([c[i] for c in cuts]) for i in range(n)]
    rules = [Rule(tuple(at_least(doms[i], cuts[0][i]) for i in range(n)), "well"),
             Rule(tuple(at_least(doms[i], cuts[1][i]) for i in range(n)), "adequate")]
    for i in range(n):
        rules.append(Rule(tuple(below(doms[k], cuts[2][k]) if k == i else doms[k].full for k in range(n)),
                          "significantly under"))
    rules.append(Rule(tuple(d.full for d in doms), "under"))
    return Table([f"r{i}" for i in range(n)], doms, rules, "F")


AQ_NAMES = ["Good", "Moderate", "Sensitive", "Unhealthy", "Very unhealthy", "Hazardous"]
AQ = {  # first value of each category above Good, 40 CFR 58 App. G Table 2, in the unit of the table
    "PM2.5": [9.1, 35.5, 55.5, 125.5, 225.5], "PM10": [55, 155, 255, 355, 425],
    "O3": [0.055, 0.071, 0.086, 0.106], "CO": [4.5, 9.5, 12.5, 15.5, 30.5],
    "SO2": [36, 76, 186], "NO2": [54, 101, 361, 650, 1250]}


def aqi():
    """The highest category of any pollutant wins: hit policy Priority."""
    names = list(AQ)
    doms = [Numeric(AQ[p]) for p in names]
    rules = [Rule(tuple(at_least(doms[k], c) if k == i else doms[k].full for k in range(len(names))), AQ_NAMES[j + 1])
             for i, p in enumerate(names) for j, c in enumerate(AQ[p])]
    rules.append(Rule(tuple(d.full for d in doms), "Good"))
    return Table(names, doms, rules, "P", priority=AQ_NAMES[::-1])


# ------------------------------------------------------------------ histories: entity -> list of (values or None)
def fdic(folder, fields, keep="positive"):
    """keep: positive = leave out rows with a ratio of zero or below; negative = keep rows with a negative ratio
    (possible values) and leave out only zeros; all = keep every complete row."""
    rows = {}
    raw = 0
    for f in sorted((DATA / folder).glob("*.json")):
        for x in json.load(open(f)).get("data", []):
            raw += 1
            x = x["data"]
            rows[x["CERT"], x["REPDTE"]] = [x.get(k) for k in fields]
    dates = sorted({d for _, d in rows})
    ents = collections.defaultdict(lambda: [None] * len(dates))
    n = collections.Counter()
    for (c, d), v in rows.items():
        kind = "missing" if None in v else "negative" if min(v) < 0 else "zero" if min(v) == 0 else "positive"
        n[kind] += 1
        if kind == "positive" or keep == "all" and kind != "missing" or keep == "negative" and kind == "negative":
            ents[c][dates.index(d)] = tuple(map(float, v))
    print(folder, "| downloaded: rows", raw, "distinct bank-quarters", len(rows), "banks", len({c for c, _ in rows}),
          "quarters", len(dates), "| rows with a missing ratio", n["missing"], "a negative ratio", n["negative"], "a zero ratio",
          n["zero"], "| kept: rows", sum(v is not None for s in ents.values() for v in s), "banks", len(ents))
    return dict(ents), dates


def beijing():
    z = zipfile.ZipFile(DATA / "beijing.zip")
    inner = zipfile.ZipFile(io.BytesIO(z.read("PRSA2017_Data_20130301-20170228.zip")))
    # averaging window (h), factor from ug/m3 to the unit of the table at 25 C, digits kept (truncated)
    spec = {"PM2.5": (24, 1, 1), "PM10": (24, 1, 0), "O3": (8, 24.45 / 48.00 / 1000, 3),
            "CO": (8, 24.45 / 28.01 / 1000, 1), "SO2": (1, 24.45 / 64.07, 0), "NO2": (1, 24.45 / 46.01, 0)}
    ents, dates = {}, None
    for f in sorted(n for n in inner.namelist() if n.endswith(".csv")):
        rows = list(csv.DictReader(io.TextIOWrapper(inner.open(f), "utf8")))
        cols = []
        for p, (w, k, dig) in spec.items():
            raw = [None if r[p] in ("NA", "") else float(r[p]) * k for r in rows]
            out, s, m = [], 0.0, 0
            for i, v in enumerate(raw):
                if v is not None:
                    s, m = s + v, m + 1
                if i >= w and raw[i - w] is not None:
                    s, m = s - raw[i - w], m - 1
                ok = i >= w - 1 and m >= 0.75 * w
                out.append(int(s / m * 10 ** dig + 1e-6) / 10 ** dig if ok else None)
            cols.append(out)
        ents[rows[0]["station"]] = [None if None in v else v for v in zip(*cols)]
        dates = ["%s%02d%02d%02d" % (r["year"], int(r["month"]), int(r["day"]), int(r["hour"])) for r in rows]
    print("beijing stations", len(ents), "hours", len(dates))
    return ents, dates


# ------------------------------------------------------------------ drift envelopes
class Envelope:
    """For every input, age and level of the cached value: the interval of changes seen in training,
    cut at the alpha/2 and 1-alpha/2 quantiles (alpha = 0: minimum and maximum)."""

    def __init__(self, ents, end, ages, bins, step=1):
        self.ages = ages
        n = len(next(v for s in ents.values() for v in s if v))
        self.edges = []
        for i in range(n):
            xs = sorted(v[i] for s in ents.values() for v in s[:end] if v)
            self.edges.append(sorted({xs[len(xs) * b // bins] for b in range(1, bins)}))
        self.diff = {}
        for i in range(n):
            for k in range(1, ages + 1):
                g = [[] for _ in range(len(self.edges[i]) + 1)]
                for s in ents.values():
                    for t in range(0, end - k, step):
                        if s[t] and s[t + k]:
                            g[bisect.bisect_right(self.edges[i], s[t][i])].append(s[t + k][i] - s[t][i])
                for b, d in enumerate(g):
                    self.diff[i, k, b] = sorted(d)

    def limits(self, alpha):
        lim = {}
        for key, d in self.diff.items():
            if len(d) < 30:
                lim[key] = (-float("inf"), float("inf"))
            else:
                c = int(alpha / 2 * len(d))
                lim[key] = (d[c], d[-1 - c])
        return lim


def box_function(lim, edges, ages, widen=True):
    """Interval of values that input i may have now.  widen: the interval always contains the cached value
    (no change is always possible); without it, a decile that drifts one way can exclude the cached value."""
    def box(i, x, age):
        if age > ages:
            return (-float("inf"), float("inf"))
        a, b = lim[i, age, bisect.bisect_right(edges[i], x)]
        return (x + min(a, 0), x + max(b, 0)) if widen else (x + a, x + b)
    return box


def distance_function(scale, c):
    """The simple rule: +- c * (standard deviation of a one-step change) * sqrt(age)."""
    return lambda i, x, age: (x - c * scale[i] * age ** 0.5, x + c * scale[i] * age ** 0.5)


# ------------------------------------------------------------------ policies
# counters kept per entity and time block
FIELDS = ["decisions", "wrong", "reads", "calls", "rounds",   # calls: decisions with a read; rounds: read rounds in sequence
          "optimistic",                                        # wrong and better than the true outcome
          "reused", "wrong_reused",                            # decisions answered without any read
          "stale", "left_envelope", "left_box",                # stale inputs, value outside envelope / outside its atoms
          "any_left", "reused_any_left", "reused_left",        # decisions with a left box, all and among reused; inputs among reused
          "read_outside", "reopened", "extra_reads",           # reads outside the envelope; boxes unsafe after a read; reads this caused
          "no_cached",                                         # boxes that do not contain the cached value
          "initial", "reports", "polls", "installs",           # push only
          "any_env", "reused_any_env", "reused_env"]           # as any_left ... but for the numeric envelope instead of its atoms
K = {f: k for k, f in enumerate(FIELDS)}


class Sim:
    def __init__(self, table, ents, start, seed=5, stop=None, order=None, block=1):
        self.t, self.c = table, compile_table(table)
        self.ents, self.start, self.seed, self.stop = ents, start, seed, stop
        self.n, self.block = table.n, block
        self.rank = {o: k for k, o in enumerate(order or [])}   # position in the list from best to worst outcome
        self.memo_safe, self.memo_ess, self.memo_rep = {}, {}, {}
        self.truth = {e: [self.t.eval(v) if v else None for v in s] for e, s in ents.items()}

    def safe(self, box):
        if box not in self.memo_safe:
            self.memo_safe[box] = self.c.is_safe(box)
        return self.memo_safe[box]

    def ess(self, box):
        if box not in self.memo_ess:
            self.memo_ess[box] = sorted(self.c.essential(box))
        return self.memo_ess[box]

    def rep(self, box):
        """Outcome of one point of the box; the outcome of all of them if the box is safe."""
        if box not in self.memo_rep:
            self.memo_rep[box] = self.t.eval_atoms([next(atoms_of(m)) for m in box])
        return self.memo_rep[box]

    def run(self, policy):
        """-> array entity x time block x counter"""
        rng = random.Random(self.seed)
        last = self.stop or max(map(len, self.ents.values()))
        blocks = (last - self.start - 1) // self.block + 1
        out = np.zeros((len(self.ents), blocks, len(FIELDS)), dtype=np.int64)
        for k, (e, s) in enumerate(self.ents.items()):
            count = [[0] * len(FIELDS) for _ in range(blocks)]
            truth = self.truth[e]
            for t, o, c in policy(s, rng, count):
                c[0] += 1
                if o != truth[t]:
                    c[1] += 1
                    c[5] += self.rank.get(o, 0) < self.rank.get(truth[t], 0)
            out[k] = count
        return out

    def steps(self, s, count):
        for t in range(self.start, self.stop or len(s)):
            if s[t] is not None:
                yield t, s[t], count[(t - self.start) // self.block]

    def ttl(self, k):
        def policy(s, rng, count):
            last, phase = None, int(rng.random() * k)         # one draw per entity, see tuned_ttl.py
            for t, v, c in self.steps(s, count):
                if last is None or t - last >= k:
                    c[2] += self.n
                    c[3] += 1
                    c[4] += 1
                    last, out = (t - phase if last is None else t), self.t.eval(v)
                yield t, out, c
        return policy

    def never(self):
        return self.ttl(10 ** 9)

    def region(self, box_of, mode):
        """What is read if the box is unsafe:  all | once = Ess(B) in one round | adaptive = one essential input
        after the other.  Two rules without the decision logic:  column = every input whose envelope crosses a
        threshold of its own column;  single = each input judged alone (unsound).
        After a read the box is built again from the values that were read.  If one of them lies outside its
        envelope, the new box can be unsafe, and reading goes on."""
        dom, n, k = self.t.domains, self.n, K

        def policy(s, rng, count):
            x = when = None
            for t, v, c in self.steps(s, count):
                if x is None:
                    x, when = list(v), [t] * n
                    c[2] += n
                    c[3] += 1
                    c[4] += 1
                    yield t, self.t.eval(v), c
                    continue
                now = [1 << dom[i].atom(v[i]) for i in range(n)]
                box, left, env = [], [], 0
                for i in range(n):
                    if when[i] == t:
                        box.append(now[i])
                        continue
                    lo, hi = box_of(i, x[i], t - when[i])
                    box.append(dom[i].interval(lo, hi))
                    c[k["stale"]] += 1
                    c[k["left_envelope"]] += not lo <= v[i] <= hi
                    env += not lo <= v[i] <= hi
                    c[k["no_cached"]] += not lo <= x[i] <= hi
                    if not box[i] & now[i]:
                        c[k["left_box"]] += 1
                        left.append(i)
                c[k["any_left"]] += bool(left)
                c[k["any_env"]] += env > 0
                box = tuple(box)
                if mode == "single":
                    pt = tuple(1 << dom[i].atom(x[i]) for i in range(n))
                    need = [i for i in range(n) if not self.safe(pt[:i] + (box[i],) + pt[i + 1:])]
                elif mode == "column":
                    need = [i for i in range(n) if box[i] & (box[i] - 1)]
                else:
                    need = [] if self.safe(box) else None
                if need == []:
                    c[k["reused"]] += 1
                    c[k["reused_any_left"]] += bool(left)
                    c[k["reused_left"]] += len(left)
                    c[k["reused_any_env"]] += env > 0
                    c[k["reused_env"]] += env
                first = True
                while need != []:
                    if need is None:
                        need = list(range(n)) if mode == "all" else self.ess(box)
                        if mode == "adaptive":
                            need = [max(need, key=lambda i: popcount(box[i]))]
                    out = [i for i in need if not box[i] & now[i]]
                    c[k["read_outside"]] += len(out)
                    for i in need:
                        x[i], when[i] = v[i], t
                        box = box[:i] + (now[i],) + box[i + 1:]
                    c[2] += len(need)
                    c[3] += first
                    c[4] += 1
                    if not first and mode != "adaptive":
                        c[k["reopened"]] += 1
                        c[k["extra_reads"]] += len(need)
                    first = False
                    need = [] if mode in ("single", "column") or self.safe(box) else None
                if mode == "single":
                    o = self.t.eval(x)
                else:
                    o = self.rep(box)
                    # soundness: without a read-free input outside its box the outcome is right
                    assert o == self.t.eval(v) or any(not box[i] & now[i] for i in range(n))
                if first:
                    c[k["wrong_reused"]] += o != self.t.eval(v)
                yield t, o, c
        return policy

    def push(self):
        """Sources know a zone and report only when their value leaves it.  No drift assumption, no delay.
        reports: values sent because a zone was left; polls: other inputs asked because the box of zones became
        unsafe; installs: zones sent to a source."""
        dom, n, k = self.t.domains, self.n, K

        def grow(box, i):
            """Widest run of atoms around box[i] that keeps the box safe."""
            atoms = list(atoms_of(dom[i].full))
            lo = atoms.index(next(atoms_of(box[i])))
            hi = lo + popcount(box[i]) - 1
            for step in (-1, 1):
                while True:
                    j = lo - 1 if step < 0 else hi + 1
                    if not 0 <= j < len(atoms):
                        break
                    b = box[:i] + (box[i] | 1 << atoms[j],) + box[i + 1:]
                    if not self.safe(b):
                        break
                    box = b
                    lo, hi = (j, hi) if step < 0 else (lo, j)
            return box

        def policy(s, rng, count):
            zone = None
            for t, v, c in self.steps(s, count):
                cell = tuple(1 << dom[i].atom(v[i]) for i in range(n))
                if zone is None:
                    zone = cell
                    c[2] += n
                    c[k["initial"]] += n
                    c[k["installs"]] += n
                    for i in range(n):
                        zone = grow(zone, i)
                else:
                    out = [i for i in range(n) if not zone[i] & cell[i]]
                    if out:
                        c[2] += len(out)
                        c[k["reports"]] += len(out)
                        zone = tuple(cell[i] if i in out else zone[i] for i in range(n))
                        fresh = set(out)
                        if not self.safe(zone):            # ask for the inputs that matter, zones included
                            for i in self.ess(zone):
                                if i not in fresh:
                                    c[2] += 1
                                    c[k["polls"]] += 1
                                    zone = zone[:i] + (cell[i],) + zone[i + 1:]
                                    fresh.add(i)
                        for i in sorted(fresh):
                            zone = grow(zone, i)
                        c[k["installs"]] += len(fresh)
                assert self.safe(zone)
                yield t, self.rep(zone), c
        return policy

    def events(self):
        """One message for every change of an input value (event-driven update, no delay, no loss)."""
        def policy(s, rng, count):
            old = None
            for t, v, c in self.steps(s, count):
                c[2] += self.n if old is None else sum(a != b for a, b in zip(old, v))
                old = v
                yield t, self.t.eval(v), c
        return policy


def summary(arr, seed=11, boots=1000):
    """Totals and 95% bootstrap intervals over entities."""
    tot = arr.sum((0, 1))
    per = arr.sum(1).astype(float)
    pick = np.random.default_rng(seed).integers(0, len(per), (boots, len(per)))
    bs = np.array([per[q][:, :3].sum(0) for q in pick])
    ci = lambda x: [float(v) for v in np.quantile(x, [0.025, 0.975])]
    out = {f: int(v) for f, v in zip(FIELDS, tot)}
    return dict(out, error=tot[1] / tot[0], reads_per_decision=tot[2] / tot[0],
                error_ci=ci(bs[:, 1] / bs[:, 0]), reads_ci=ci(bs[:, 2] / bs[:, 0]))


WORK = {}
REGION = ("all", "once", "adaptive", "single", "column")


def start_worker(state):
    table, ents, start, stop, lims, edges, ages, scale, order, block = state
    WORK.update(sim=Sim(table, ents, start, stop=stop, order=order, block=block), lims=lims, edges=edges, ages=ages, scale=scale)


def one_policy(plan):
    kind, par = plan
    sim = WORK["sim"]
    if kind in REGION:
        p = sim.region(box_function(WORK["lims"][par], WORK["edges"], WORK["ages"]), kind)
    elif kind == "narrow":                   # once, but the envelope need not contain the cached value
        p = sim.region(box_function(WORK["lims"][par], WORK["edges"], WORK["ages"], widen=False), "once")
    elif kind == "distance":
        p = sim.region(distance_function(WORK["scale"], par), "column")
    else:
        p = sim.ttl(par) if kind == "ttl" else getattr(sim, kind)()
    return sim.run(p)


PCA_ORDER = ["well", "adequate", "under", "significantly under"]      # from best to worst
OLD = ["RBCRWAJ", "IDT1RWAJR", "RBC1AAJ"]
CASES = {
    "fdic08": dict(load=lambda: fdic("fdic_2008_2011", ["RBCRWAJ", "IDT1RWAJR", "RBC1AAJ"]),
                   table=lambda: pca([(10, 6, 5), (8, 4, 4), (6, 3, 3)]), split=8, ages=7, bins=10,
                   ttl=[1, 2, 3, 4, 6, 8], order=PCA_ORDER, block=1),
    "fdic24": dict(load=lambda: fdic("fdic_2024_2026", ["RBCRWAJ", "IDT1RWAJR", "RBCT1CER", "RBC1AAJ"]),
                   table=lambda: pca([(10, 8, 6.5, 5), (8, 6, 4.5, 4), (6, 4, 3, 3)]), split=6, ages=5, bins=10,
                   ttl=[1, 2, 3, 4, 5], order=PCA_ORDER, block=1),
    # sensitivity: other treatments of the rows with a ratio of zero or below
    "fdic08neg": dict(load=lambda: fdic("fdic_2008_2011", OLD, "negative"), table=lambda: pca([(10, 6, 5), (8, 4, 4), (6, 3, 3)]),
                      split=8, ages=7, bins=10, ttl=[1, 2, 3, 4, 6, 8], order=PCA_ORDER, block=1),
    "fdic08all": dict(load=lambda: fdic("fdic_2008_2011", OLD, "all"), table=lambda: pca([(10, 6, 5), (8, 4, 4), (6, 3, 3)]),
                      split=8, ages=7, bins=10, ttl=[1, 2, 3, 4, 6, 8], order=PCA_ORDER, block=1),
    "beijing": dict(load=beijing, table=aqi, split=24 * 730, ages=48, bins=10, step=3,
                    ttl=[1, 2, 3, 4, 6, 8, 12, 24, 48], order=AQ_NAMES, block=730),
}
ALPHAS = [0.2, 0.1, 0.05, 0.02, 0.01, 0.002, 0]
MARGINS = [0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 3, 4]


def one_step_scale(ents, end, n):
    """Standard deviation of a one-step change of every input in the learning period."""
    d = [[] for _ in range(n)]
    for s in ents.values():
        for t in range(end - 1):
            if s[t] and s[t + 1]:
                for i in range(n):
                    d[i].append(s[t + 1][i] - s[t][i])
    return [float(np.std(x)) for x in d]


def main(names):
    for name in names:
        cfg = CASES[name]
        ents, dates = cfg["load"]()
        split = cfg["split"]
        table = cfg["table"]()
        sim = Sim(table, ents, split)
        env = Envelope(ents, split, cfg["ages"], cfg["bins"], cfg.get("step", 1))
        out = dict(case=name, first_test=dates[split], last=dates[-1], entities=len(ents),
                   regions=len(sim.c.regions), rules=len(sim.t.rules), rows=[])
        pairs = ch = 0
        for tr in sim.truth.values():
            for a, b in zip(tr[split:], tr[split + 1:]):
                if a is not None and b is not None:
                    pairs, ch = pairs + 1, ch + (a != b)
        out["step_pairs"], out["step_changes"] = pairs, ch
        # learned quantiles: groups with fewer than 30 pairs, groups that exclude "no change", nesting over age
        size = [len(d) for d in env.diff.values()]
        out["groups"] = dict(count=len(size), sparse=sum(x < 30 for x in size), smallest=min(size), median=int(np.median(size)))
        lims = {a: env.limits(a) for a in ALPHAS}
        out["excludes_no_change"] = {str(a): sum(not l <= 0 <= h for l, h in lims[a].values()) for a in ALPHAS}
        out["not_nested"] = {str(a): sum(k > 1 and not (min(lims[a][i, k, b][0], 0) <= min(lims[a][i, k - 1, b][0], 0)
                                                       and max(lims[a][i, k, b][1], 0) >= max(lims[a][i, k - 1, b][1], 0))
                                         for i, k, b in lims[a]) for a in ALPHAS}
        print({k: v for k, v in out.items() if k != "rows"})
        plans = [("ttl", k) for k in cfg["ttl"]] + [("never", None), ("events", None), ("push", None)] + \
                [(m, a) for a in ALPHAS for m in (*REGION, "narrow")] + [("distance", c) for c in MARGINS]
        scale = one_step_scale(ents, split, table.n)
        state = (table, ents, split, None, lims, env.edges, env.ages, scale, cfg["order"], cfg["block"])
        raw = {}
        with ProcessPoolExecutor(min(8, len(plans)), initializer=start_worker, initargs=(state,)) as pool:
            for (kind, par), arr in zip(plans, pool.map(one_policy, plans)):
                s = summary(arr)
                raw[f"{kind}|{par}"] = arr
                out["rows"].append(dict(policy=kind, parameter=par, **s))
                print(f"  {kind:9}{'' if par is None else par!s:>7}  wrong {s['wrong']:6} = {100 * s['error']:7.3f}% "
                      f"[{100 * s['error_ci'][0]:.3f}, {100 * s['error_ci'][1]:.3f}]  reads/decision {s['reads_per_decision']:.3f}"
                      f"  calls {s['calls'] / s['decisions']:.3f}", flush=True)
        json.dump(out, open(f"results/replay_{name}.json", "w"), indent=1)
        np.savez_compressed(f"results/raw_{name}.npz", entities=np.array(list(ents), dtype=str), fields=np.array(FIELDS), **raw)


if __name__ == "__main__":
    main(sys.argv[1:] or ["fdic08", "fdic24", "beijing"])
