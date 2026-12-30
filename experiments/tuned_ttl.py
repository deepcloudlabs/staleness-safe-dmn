"""A stronger baseline: one TTL per input, tuned on the learning period only.

fdic08, fdic24   every vector of the grid is tried (exhaustive)
beijing          10^6 vectors are too many.  We minimise  errors + weight * reads  by coordinate descent for many
                 weights and from two starting points; the result is a good but not provably optimal front.
Start.  The first request of an entity reads all inputs.  Input i is read again at the first request at which at least
k_i - floor(u * k_i) steps have passed, and from then on whenever its age is at least k_i.  The shorter first period keeps the
entities from expiring at the same time.
  common        one number u per entity, input i starts at phase floor(u * k_i).  Equal expiry times then expire
                together, and the vector (k,...,k) is the same policy as one TTL of k steps (test_replay.py)
  independent   one number per input.  Same expected reads, but spread over more calls
Both rules are tuned separately in the learning period.  With other seeds the kept vectors are run again.

Kept are the vectors on the lower convex hull of (reads, errors) in the learning period.  They are then run
on the test period.  Output: results/tuned_<case>.json and results/raw_tuned_<case>.npz, for the second rule with
the suffix _independent.
"""
import itertools
import json
import random
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from replay import CASES, Sim, summary, FIELDS

GRID = {"fdic08": [1, 2, 3, 4, 6, 8], "fdic24": [1, 2, 3, 4, 5], "beijing": [1, 2, 3, 4, 6, 8, 12, 24, 48, 96]}
SEEDS = range(21, 30)                    # nine more draws of the phases
S = {}


def start(state):
    table, ents, split, order, block = state
    sim = Sim(table, ents, split, order=order, block=block)
    dom = table.domains
    S.update(sim=sim, split=split, cells={}, atoms={
        e: [tuple(d.atom(x) for d, x in zip(dom, v)) if v else None for v in s] for e, s in ents.items()})


def run(job):
    """-> learning period: (errors, reads, decisions); test period: array entity x block x counter."""
    vec, part, rule, seed = job
    sim, cells, split = S["sim"], S["cells"], S["split"]
    rng, n = random.Random(seed), len(vec)
    length = max(map(len, S["atoms"].values()))
    a, b = (0, split) if part == "learn" else (split, length)
    out = np.zeros((len(S["atoms"]), (b - a - 1) // sim.block + 1, len(FIELDS)), dtype=np.int64)
    for j, (e, s) in enumerate(S["atoms"].items()):
        truth, cur = sim.truth[e], None
        if rule == "common":
            u = rng.random()
            phase = [int(u * k) for k in vec]
        else:
            phase = [int(rng.random() * k) for k in vec]
        count = [[0] * len(FIELDS) for _ in range(out.shape[1])]
        for t in range(a, b):
            v = s[t]
            if v is None:
                continue
            c = count[(t - a) // sim.block]
            if cur is None:
                cur, due = list(v), n
                nxt = [t + k - p for k, p in zip(vec, phase)]
            else:
                due = 0
                for i in range(n):
                    if t >= nxt[i]:
                        cur[i] = v[i]
                        due += 1
                        nxt[i] = t + vec[i]
            c[0] += 1
            c[2] += due
            c[3] += due > 0
            c[4] += due > 0
            key = tuple(cur)
            o = cells.get(key)
            if o is None:
                o = cells[key] = sim.t.eval_atoms(key)
            if o != truth[t]:
                c[1] += 1
                c[5] += sim.rank[o] < sim.rank[truth[t]]
        out[j] = count
    if part == "learn":
        return int(out[..., 1].sum()), int(out[..., 2].sum()), int(out[..., 0].sum())
    return out


def hull(points):
    """Vectors on the lower convex hull of (reads, errors), up to the smallest error."""
    pts = sorted((r, e, v) for v, (e, r, _) in points.items())
    h = []
    for p in pts:
        if h and p[1] >= h[-1][1]:
            continue
        while len(h) > 1 and (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0]) >= (p[1] - h[-2][1]) * (h[-1][0] - h[-2][0]):
            h.pop()
        h.append(p)
    return [v for _, _, v in h]


def search(pool, grid, n, seen, weights, rule):
    """Coordinate descent, several weights at once so that the workers are busy."""
    def ev(vs):
        new = [v for v in dict.fromkeys(vs) if v not in seen]
        seen.update(zip(new, pool.map(run, [(v, "learn", rule, 5) for v in new])))
    state = {(w, s): (grid[s],) * n for w in weights for s in (len(grid) // 2, len(grid) - 1)}
    ev(state.values())
    active = set(state)
    for _ in range(12):
        near = {k: [state[k][:i] + (g,) + state[k][i + 1:] for i in range(n)
                    for g in grid[max(0, grid.index(state[k][i]) - 2):grid.index(state[k][i]) + 3]] for k in active}
        ev(v for vs in near.values() for v in vs)
        for k in list(active):
            best = min(near[k], key=lambda v: seen[v][0] + k[0] * seen[v][1])
            cost = lambda v: seen[v][0] + k[0] * seen[v][1]
            if cost(best) < cost(state[k]):
                state[k] = best
            else:
                active.discard(k)
        if not active:
            break
    print("  vectors tried", len(seen), "descents not finished", len(active), flush=True)


def main(names):
    for name in names:
        cfg = CASES[name]
        ents, _ = cfg["load"]()
        grid, table = GRID[name], cfg["table"]()
        with ProcessPoolExecutor(8, initializer=start, initargs=((table, ents, cfg["split"], cfg["order"], cfg["block"]),)) as pool:
            for rule in ("common", "independent"):
                seen = {}
                if name == "beijing":
                    search(pool, grid, table.n, seen, [0.003 * 1.9 ** k for k in range(11)], rule)
                else:
                    vs = list(itertools.product(grid, repeat=table.n))
                    seen.update(zip(vs, pool.map(run, [(v, "learn", rule, 5) for v in vs], chunksize=4)))
                front = hull(seen)
                rows, raw = [], {}
                jobs = [(v, "test", rule, s) for s in (5, *SEEDS) for v in front]
                res = dict(zip(jobs, pool.map(run, jobs)))
                for v in front:
                    arr = res[v, "test", rule, 5]
                    raw[str(v)] = arr
                    e, r, d = seen[v]
                    other = [res[v, "test", rule, s].sum((0, 1)) for s in SEEDS]
                    rows.append(dict(policy="tuned", parameter=v, phase=rule, learn_error=e / d, learn_reads=r / d, **summary(arr),
                                     other_seeds=[dict(error=float(x[1] / x[0]), reads_per_decision=float(x[2] / x[0])) for x in other]))
                    q = rows[-1]
                    print(f"  {name} {rule} {v!s:28} learning {100 * e / d:.3f}% {r / d:.3f} | test wrong {q['wrong']:6} = "
                          f"{100 * q['error']:.3f}%  reads {q['reads_per_decision']:.4f} calls {q['calls'] / q['decisions']:.3f}", flush=True)
                tail = "" if rule == "common" else "_independent"
                json.dump(rows, open(f"results/tuned_{name}{tail}.json", "w"), indent=1)
                np.savez_compressed(f"results/raw_tuned_{name}{tail}.npz", **raw)


if __name__ == "__main__":
    main(sys.argv[1:] or list(GRID))
