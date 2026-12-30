"""Polynomial-time questions for tables whose rules do not overlap (hit policy Unique).

No compilation is needed.  Because the rules are disjoint, the part of a box that they cover can be
counted by adding up products, so "is there an input that no rule covers" is answered by comparing
two integers.  Checked here against the compiled regions and against exhaustive enumeration.
"""
import json
import random
import sys
from math import prod

from core import brute_essential, brute_outcomes, compile_table, popcount
from test_core import random_mask, random_table


def cut(a, b):
    c = tuple(x & y for x, y in zip(a, b))
    return c if all(c) else None


def volume(box):
    return prod(popcount(m) for m in box)


def met_rules(table, box):
    return [(c, r.output) for r in table.rules if (c := cut(r.tests, box))]


def has_gap(cells, box):
    """Some point of the box is covered by none of the (disjoint) cells."""
    return sum(volume(c) for c, _ in cells) < volume(box)


def outcomes_unique(table, box):
    cells = met_rules(table, box)
    out = {o for _, o in cells}
    if has_gap(cells, box):
        out.add(table.default)
    return out


def essential_unique(table, box):
    cells = met_rules(table, box)
    res = set()
    for p, (a, oa) in enumerate(cells):
        for b, ob in cells[:p]:                        # rule against rule
            if oa != ob:
                miss = [i for i in range(table.n) if not a[i] & b[i]]
                if len(miss) == 1:
                    res.add(miss[0])
        if oa == table.default:
            continue
        for i in range(table.n):                       # rule against gap, along input i
            if i in res:
                continue
            wide = a[:i] + (box[i],) + a[i + 1:]
            part = [(c, o) for d, o in cells if (c := cut(d, wide))]
            if has_gap(part, wide):
                res.add(i)
    return res


def main(runs=6000, seed=2):
    rng = random.Random(seed)
    s = dict(tables=0, boxes=0, boxes_with_gap=0, unsafe=0)
    for _ in range(runs):
        t = random_table(rng, "U")
        if rng.random() < 0.3:                         # default equal to an ordinary output
            t.default = "X"
        c = compile_table(t)
        s["tables"] += 1
        for _ in range(4):
            box = tuple(random_mask(rng, d) for d in t.domains)
            o, e = outcomes_unique(t, box), essential_unique(t, box)
            assert o == brute_outcomes(t, box) == c.outcomes(box)
            assert e == brute_essential(t, box) == c.essential(box)
            s["boxes"] += 1
            s["boxes_with_gap"] += has_gap(met_rules(t, box), box)
            s["unsafe"] += len(o) > 1
    return s


if __name__ == "__main__":
    s = main(int(sys.argv[1]) if len(sys.argv) > 1 else 6000)
    print(json.dumps(s, indent=1))
    json.dump(s, open("results/unique_direct.json", "w"), indent=1)
