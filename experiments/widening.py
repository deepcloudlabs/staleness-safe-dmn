"""What does it change that every learned envelope is extended to contain "no change"?

Pull with Ess(B) is run again.  For every stale input and every request, the box with the extension is compared with the
box without it: side that excludes the cached value, side that meets other atoms, box with another answer to "safe?",
box with other essential inputs.  The totals must equal those stored by replay.py.
A small table shows that the extension can matter: x >= 1, cached 0, learned changes [1, 2]."""
import json
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from core import Numeric, Rule, Table, compile_table
from replay import ALPHAS, CASES, FIELDS, Envelope, Sim, box_function

W = {}


def example():
    d = Numeric([1])
    c = compile_table(Table(["x"], [d], [Rule((d.interval(1, float("inf")),), 1)], default=0))
    assert c.is_safe((d.interval(1, 2),)) and not c.is_safe((d.interval(0, 2),))
    return dict(cached=0, without="safe, outcome 1", with_extension="unsafe, read x")


def start(state):
    W.update(sim=Sim(*state[:3]), env=state[3])


def one(alpha):
    sim, env = W["sim"], W["env"]
    dom, n = sim.t.domains, sim.n
    wide, bare = (box_function(env.limits(alpha), env.edges, env.ages, widen=w) for w in (True, False))
    c = dict.fromkeys(("decisions", "wrong", "reads", "stale", "excludes_cached_value", "excludes_cached_atom", "other_atoms",
                       "boxes_with_other_atoms", "other_safety", "other_essential"), 0)
    for e, s in sim.ents.items():
        x = when = None
        for t in range(sim.start, len(s)):
            v = s[t]
            if v is None:
                continue
            c["decisions"] += 1
            if x is None:
                x, when = list(v), [t] * n
                c["reads"] += n
                continue
            now = [1 << dom[i].atom(v[i]) for i in range(n)]
            A, B = [], []
            for i in range(n):
                if when[i] == t:
                    A.append(now[i]), B.append(now[i])
                    continue
                c["stale"] += 1
                a, b = wide(i, x[i], t - when[i]), bare(i, x[i], t - when[i])
                A.append(dom[i].interval(*a)), B.append(dom[i].interval(*b))
                c["excludes_cached_value"] += not b[0] <= x[i] <= b[1]
                c["excludes_cached_atom"] += not B[-1] >> dom[i].atom(x[i]) & 1
                c["other_atoms"] += A[-1] != B[-1]
            A, B = tuple(A), tuple(B)
            if A != B:
                c["boxes_with_other_atoms"] += 1
                c["other_safety"] += sim.safe(A) != sim.safe(B)
                c["other_essential"] += sim.ess(A) != sim.ess(B)
            while not sim.safe(A):
                for i in sim.ess(A):
                    x[i], when[i] = v[i], t
                    A = A[:i] + (now[i],) + A[i + 1:]
                    c["reads"] += 1
            c["wrong"] += sim.rep(A) != sim.truth[e][t]
    return c


def main(names):
    out = dict(example=example())
    for name in names:
        cfg = CASES[name]
        ents, _ = cfg["load"]()
        table, split = cfg["table"](), cfg["split"]
        env = Envelope(ents, split, cfg["ages"], cfg["bins"], cfg.get("step", 1))
        raw = np.load(f"results/raw_{name}.npz")
        with ProcessPoolExecutor(7, initializer=start, initargs=((table, ents, split, env),)) as pool:
            for a, c in zip(ALPHAS, pool.map(one, ALPHAS)):
                r = raw[f"once|{a}"].sum((0, 1))
                assert all(c[f] == r[FIELDS.index(f)] for f in ("decisions", "wrong", "reads", "stale")), (name, a)
                c["same_run_without_extension"] = bool(np.array_equal(*(np.delete(raw[f"{m}|{a}"], FIELDS.index("no_cached"), -1)
                                                                        for m in ("once", "narrow"))))
                out[f"{name} {a}"] = c
                print(name, a, c, flush=True)
    json.dump(out, open("results/widening.json", "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or ["fdic08", "beijing"])
