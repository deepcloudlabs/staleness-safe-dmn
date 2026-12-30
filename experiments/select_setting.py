"""Choice of the setting without a look at the test period.

For a target error, every method takes the cheapest setting whose error in the LEARNING period is at most the
target.  Envelopes are cross-fitted: learned on one half of the entities and tried on the other half, over the
whole learning period.  The chosen setting (with envelopes learned on all entities) is then read off the test
results of replay.py and tuned_ttl.py.  No interpolation is involved."""
import json
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from replay import ALPHAS, CASES, MARGINS, Envelope, one_policy, one_step_scale, start_worker

TARGETS = [0.03, 0.01, 0.003, 0.001]


def main(names):
    for name in names:
        cfg = CASES[name]
        ents, _ = cfg["load"]()
        table, split = cfg["table"](), cfg["split"]
        keys = list(ents)
        plans = [(m, a) for m in ("once", "column") for a in ALPHAS] + [("distance", c) for c in MARGINS]
        tot = {p: np.zeros(3) for p in plans}
        for f in (0, 1):
            fit, held = ({k: ents[k] for k in keys[g::2]} for g in (f, 1 - f))
            env = Envelope(fit, split, cfg["ages"], cfg["bins"], cfg.get("step", 1))
            state = (table, held, 0, split, {a: env.limits(a) for a in ALPHAS}, env.edges, env.ages,
                     one_step_scale(fit, split, table.n), cfg["order"], split)
            with ProcessPoolExecutor(8, initializer=start_worker, initargs=(state,)) as pool:
                for p, arr in zip(plans, pool.map(one_policy, plans)):
                    tot[p] += arr[..., :3].sum((0, 1))
        test = {(r["policy"], r["parameter"]): r for r in json.load(open(f"results/replay_{name}.json"))["rows"]}
        tuned = json.load(open(f"results/tuned_{name}.json"))
        out = dict(learning={f"{m}|{a}": dict(error=t[1] / t[0], reads=t[2] / t[0]) for (m, a), t in tot.items()}, targets=[])
        for eps in TARGETS:
            row = dict(target=eps)
            for m in ("once", "column", "distance"):
                ok = [(t[2] / t[0], p) for p, t in tot.items() if p[0] == m and t[1] / t[0] <= eps]
                if ok:
                    p = min(ok)[1]
                    row[m] = dict(parameter=p[1], error=test[p]["error"], reads=test[p]["reads_per_decision"], wrong=test[p]["wrong"])
            ok = [(r["learn_reads"], k) for k, r in enumerate(tuned) if r["learn_error"] <= eps]
            r = tuned[min(ok)[1]]
            row["tuned"] = dict(parameter=r["parameter"], error=r["error"], reads=r["reads_per_decision"], wrong=r["wrong"])
            out["targets"].append(row)
            print(name, f"target {100 * eps:g}%", " | ".join(
                f"{m} {row[m]['parameter']}: {100 * row[m]['error']:.3f}% {row[m]['reads']:.3f} reads"
                for m in ("tuned", "once", "column", "distance") if m in row), flush=True)
        json.dump(out, open(f"results/select_{name}.json", "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or ["fdic08", "beijing"])
