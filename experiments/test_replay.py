"""One TTL (replay.py) and a vector of equal expiry times (tuned_ttl.py) are two programs for the same policy.

With a common phase they must agree in every counter of every entity and time block, also over gaps in the history.
With independent phases they are different policies.  Traces of one history show where they part."""
import json
import random

import numpy as np

import tuned_ttl
from replay import CASES, FIELDS, Sim


def trace_one(s, k, u):
    """One TTL: list of (step, read?) with phase floor(u*k), the rule of Sim.ttl."""
    last, out = None, []
    for t, v in enumerate(s):
        if v is None:
            continue
        read = last is None or t - last >= k
        if read:
            last = t - int(u * k) if last is None else t
        out.append((t, (int(read),) * 3))
    return out


def trace_vector(s, vec, us):
    """Expiry time per input, the rule of tuned_ttl.run."""
    nxt, out = None, []
    for t, v in enumerate(s):
        if v is None:
            continue
        if nxt is None:
            nxt, due = [t + k - int(u * k) for k, u in zip(vec, us)], (1,) * len(vec)
        else:
            due = tuple(int(t >= n) for n in nxt)
            nxt = [t + k if d else n for k, d, n in zip(vec, due, nxt)]
        out.append((t, due))
    return out


def main():
    full = [1] * 16
    gap = [1] * 5 + [None] + [1] * 10
    due = [1] * 4 + [None] + [1] * 11                            # the step at which the first period ends is missing
    res, rng, n = {}, random.Random(1), 0
    for name, s in (("complete", full), ("one quarter missing", gap), ("the due quarter missing", due)):
        for _ in range(2000 if name != "the due quarter missing" else 1000):
            k, u = rng.randint(1, 10), rng.random()
            assert trace_one(s, k, u) == trace_vector(s, (k,) * 3, (u,) * 3)
            n += 1
        same, other = trace_vector(s, (8,) * 3, (.5,) * 3), trace_vector(s, (8,) * 3, (.5, .1, .9))
        res[name] = {w: dict(read_at=[(t, "".join(map(str, d))) for t, d in q if any(d)], reads=sum(sum(d) for _, d in q),
                             calls=sum(any(d) for _, d in q)) for w, q in (("common phase", same), ("independent phases", other))}
    steps = lambda name: [t for t, _ in res[name]["common phase"]["read_at"]]
    assert steps("complete") == steps("one quarter missing") == [0, 4, 12] and steps("the due quarter missing") == [0, 5, 13]
    out = dict(random_traces=n, differences=0, example_k8=res, histories={})
    for name in ("fdic08", "beijing"):
        cfg = CASES[name]
        ents, dates = cfg["load"]()
        if name == "beijing":                                    # the first 3 000 hours of the test period are enough here
            ents = {e: s[:cfg["split"] + 3000] for e, s in ents.items()}
        last = max(map(len, ents.values())) - 1
        out["histories"][f"{name} sample"] = dict(entities=len(ents), names=sorted(ents) if name == "beijing" else "all banks", split_index=cfg["split"],
                                                  first=dates[cfg["split"]], last=dates[last], time_block=cfg["block"], part_of_the_test="all" if last == len(dates) - 1 else "first 3000 hours")
        table = cfg["table"]()
        sim = Sim(table, ents, cfg["split"], order=cfg["order"], block=cfg["block"])
        tuned_ttl.start((table, ents, cfg["split"], cfg["order"], cfg["block"]))
        for k in cfg["ttl"]:
            a, b = sim.run(sim.ttl(k)), tuned_ttl.run(((k,) * table.n, "test", "common", 5))
            c = tuned_ttl.run(((k,) * table.n, "test", "independent", 5))
            assert np.array_equal(a, b), (name, k)
            f = lambda x: {q: int(x[..., FIELDS.index(q)].sum()) for q in ("decisions", "wrong", "reads", "calls")}
            out["histories"][f"{name} k={k}"] = dict(one_ttl=f(a), equal_vector_common_phase=f(b), equal_vector_independent_phases=f(c))
            print(name, k, f(a), "| same with a common phase | independent", f(c))
    json.dump(out, open("results/test_replay.json", "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
