"""Checks the algorithms of core.py against exhaustive enumeration on random small tables."""
import json
import random
import sys
from fractions import Fraction as Fr
from math import inf

from core import (Categorical, Numeric, Rule, Table, atoms_of, brute_essential, brute_outcomes,
                  brute_valid_sets, Diagram, compile_table)


def random_domain(rng):
    if rng.random() < 0.7:
        return Numeric(rng.sample(range(0, 20), rng.randint(1, 3)), integer=rng.random() < 0.3)
    return Categorical("abc"[:rng.randint(1, 3)])


def random_mask(rng, d):
    if rng.random() < 0.25:
        return d.full
    if isinstance(d, Numeric):
        a, b = sorted(rng.choices(range(d.size), k=2))
        m = ((1 << (b + 1)) - 1) & ~((1 << a) - 1) & d.full
    else:
        m = rng.randint(1, d.full)
    return m or d.full


def random_table(rng, hit):
    n = rng.randint(1, 4)
    doms = [random_domain(rng) for _ in range(n)]
    rules = []
    for _ in range(rng.randint(1, 6)):
        tests = tuple(random_mask(rng, d) for d in doms)
        if hit == "U" and any(all(a & b for a, b in zip(tests, r.tests)) for r in rules):
            continue
        rules.append(Rule(tests, rng.choice("XYZ") if hit != "A" else "X"))
    return Table([f"i{k}" for k in range(n)], doms, rules, hit, priority=list("XYZ"))


def main(runs=4000, seed=1):
    rng = random.Random(seed)
    stats = dict(tables=0, boxes=0, safe=0, unsafe=0, essential_equal=0, unique_minimum=0,
                 useless_refresh=0, lifetime=0, still_certain_at_T=0, uncertain_at_T=0, infinite_lifetime=0, cells=0)
    for k in range(runs):
        t = random_table(rng, "UAFPC"[k % 5])
        c = compile_table(t)
        g = Diagram(t)
        assert g.paths() == len(c.regions)
        full = [d.full for d in t.domains]
        # the regions are disjoint, cover the domain and carry the right outcome
        size = 1
        for m in full:
            size *= bin(m).count("1")
        total = 0
        for r in c.regions:
            v = 1
            for m in r.box:
                v *= bin(m).count("1")
            total += v
            assert brute_outcomes(t, r.box) == {r.output}
        assert total == size
        for p in range(len(c.regions)):
            for q in range(p):
                assert not all(a & b for a, b in zip(c.regions[p].box, c.regions[q].box))
        stats["tables"] += 1
        stats["cells"] += size
        for _ in range(4):
            box = [random_mask(rng, d) for d in t.domains]
            outs = brute_outcomes(t, box)
            assert c.outcomes(box) == outs
            safe = c.is_safe(box)
            assert safe == (len(outs) == 1)
            stats["safe" if safe else "unsafe"] += 1
            ess = c.essential(box)
            assert ess == brute_essential(t, box) == g.essential(box)
            assert g.outcomes(box) == outs
            assert safe == (not ess)
            stats["essential_equal"] += 1
            # the essential inputs are the unique smallest set that settles the outcome
            good = brute_valid_sets(t, box)
            assert frozenset(ess) in good and all(ess <= g for g in good)
            stats["unique_minimum"] += 1
            # refreshing an input that is not essential changes neither safety nor the essential set
            for i in set(range(t.n)) - ess:
                a = rng.choice(list(atoms_of(box[i])))
                b2 = list(box)
                b2[i] = 1 << a
                assert c.is_safe(b2) == safe and c.essential(b2) == ess
                stats["useless_refresh"] += 1
            stats["boxes"] += 1
        # lifetime: closed form against a scan over all critical times
        if all(isinstance(d, Numeric) and not d.integer for d in t.domains):
            x = [Fr(rng.randint(-2, 44), 2) for _ in range(t.n)]
            sp = [(Fr(rng.randint(0, 3)), Fr(rng.randint(0, 3))) for _ in range(t.n)]

            def reach(i, mask):
                return min(t.domains[i].reach(x[i], a, *sp[i]) for a in atoms_of(mask))

            T = c.lifetime(x, reach)
            crit = sorted({abs(x[i] - cut) / s for i in range(t.n) for cut in t.domains[i].cuts
                           for s in sp[i] if s} | {Fr(0)})
            probe = [y for a, b in zip(crit, crit[1:] + [crit[-1] + 1]) for y in (a, (a + b) / 2)]
            ref = inf
            for y in probe:
                box = [t.domains[i].interval(x[i] - sp[i][0] * y, x[i] + sp[i][1] * y) for i in range(t.n)]
                if not c.is_safe(box):
                    ref = max((z for z in crit if z <= y), default=0)
                    break
            assert T == ref, (T, ref)
            stats["lifetime"] += 1
            # the exact statement of the theorem at, before and after T, for the box at that time
            at = lambda y: c.is_safe([t.domains[i].interval(x[i] - sp[i][0] * y, x[i] + sp[i][1] * y) for i in range(t.n)])
            assert all(at(y) for y in probe if y < T) and not any(at(y) for y in probe if y > T)
            if T == inf:
                stats["infinite_lifetime"] += 1
            else:
                stats["still_certain_at_T" if at(T) else "uncertain_at_T"] += 1
    return stats


if __name__ == "__main__":
    s = main(int(sys.argv[1]) if len(sys.argv) > 1 else 4000)
    print(json.dumps(s, indent=1))
    json.dump(s, open("results/test_core.json", "w"), indent=1)
