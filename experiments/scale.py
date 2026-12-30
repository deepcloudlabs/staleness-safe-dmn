"""Running time and size on generated tables.  usage: python scale.py [full|gaps|almost|overlap|pairs]...

full     Unique, the leaves of random axis-parallel splits: the rules cover everything
gaps     the same with one rule in ten removed
almost   the same with a single rule removed
overlap  First, random boxes that overlap
Boxes: narrow = up to 11 atoms on each side of a random point; wide = every input completely unknown with
probability one half, otherwise narrow.  Every number is the time of one call after a warm-up call; every
box of either kind is measured three times and the smallest value counts.  Diagram: stopped after LIMIT seconds; the list of boxes is counted
and never written out.  Peak memory: tracemalloc, building the diagram in a separate run, for every diagram that was
finished.
"""
import json
import platform
import random
import statistics as st
import sys
import time
import tracemalloc
from concurrent.futures import ProcessPoolExecutor

from core import Diagram, Numeric, Rule, Table
from unique_direct import cut, essential_unique, met_rules, outcomes_unique

LIMIT = 20            # seconds for building one diagram


def mask(a, b):
    return ((1 << (b + 1)) - 1) & ~((1 << a) - 1)


def tree_table(rng, n, rules, cuts=60, outputs=4):
    doms = [Numeric(range(1, cuts + 1)) for _ in range(n)]
    leaves = [[(0, doms[0].size - 1)] * n]
    while len(leaves) < rules:
        k = rng.randrange(len(leaves))
        i = rng.randrange(n)
        a, b = leaves[k][i]
        if b - a < 2:
            continue
        c = rng.randrange(a + 1, b + 1)
        l, r = list(leaves[k]), list(leaves[k])
        l[i], r[i] = (a, c - 1), (c, b)
        leaves[k] = l
        leaves.append(r)
    return Table([f"i{i}" for i in range(n)], doms, [Rule(tuple(mask(*x) for x in l), rng.randrange(outputs)) for l in leaves], "U")


def overlap_table(rng, n, rules, cuts=20, outputs=4):
    doms = [Numeric(range(1, cuts + 1)) for _ in range(n)]
    rs = []
    for _ in range(rules):
        t = []
        for d in doms:
            a, b = sorted(rng.choices(range(d.size), k=2))
            t.append(d.full if rng.random() < .5 else mask(a, b))
        rs.append(Rule(tuple(t), rng.randrange(outputs)))
    return Table([f"i{i}" for i in range(n)], doms, rs, "F")


def boxes(rng, t, wide, k=60):
    out = []
    for _ in range(k):
        b = []
        for d in t.domains:
            a, w = rng.randrange(d.size), rng.randrange(0, 12)
            b.append(d.full if wide and rng.random() < .5 else mask(max(0, a - w), min(d.size - 1, a + w)))
        out.append(tuple(b))
    return out


def ms(f, *a, repeat=3):
    best = float("inf")
    for _ in range(repeat):
        t0 = time.perf_counter()
        r = f(*a)
        best = min(best, 1000 * (time.perf_counter() - t0))
    return r, best


def quant(x):
    x = sorted(x)
    return dict(median=st.median(x), p95=x[int(.95 * len(x))], max=x[-1])


def job(spec):
    kind, n, size = spec
    rng = random.Random(f"{kind}-{n}-{size}")
    t = overlap_table(rng, n, size) if kind == "overlap" else tree_table(rng, n, size)
    if kind == "gaps":
        t.rules = rng.sample(t.rules, len(t.rules) - len(t.rules) // 10)
    if kind == "almost":
        t.rules.pop(rng.randrange(len(t.rules)))
    row = dict(kind=kind, inputs=n, rules=len(t.rules))
    sys.setrecursionlimit(10000)
    try:
        t0 = time.perf_counter()
        d = Diagram(t, LIMIT)
        row["diagram_ms"] = 1000 * (time.perf_counter() - t0)
        row["nodes"], row["boxes_in_list"] = d.nodes, d.paths()
        tracemalloc.start()
        Diagram(t)
        row["peak_mb"] = tracemalloc.get_traced_memory()[1] / 1e6
        tracemalloc.stop()
    except TimeoutError as e:
        d, row["diagram"] = None, str(e)
        row["diagram_ms"] = 1000 * (time.perf_counter() - t0)
    for wide in (False, True):
        bs = boxes(rng, t, wide)
        w = "wide" if wide else "narrow"
        a = b = None
        if kind != "overlap":
            essential_unique(t, bs[0])
            a = [ms(essential_unique, t, x, repeat=3) for x in bs]
            row[w + "_direct"] = quant([x[1] for x in a])
            row[w + "_rules_met"] = st.mean(len(met_rules(t, x)) for x in bs)
            row[w + "_empty_at_first_input"] = st.mean(sum(not r.tests[0] & x[0] for r in t.rules) / len(t.rules) for x in bs)
            row[w + "_safe"] = sum(len(outcomes_unique(t, x)) == 1 for x in bs)
        if d is not None and d.nodes < 5000:
            d.essential(bs[0])
            b = [ms(d.essential, x, repeat=3) for x in bs[:30]]
            row[w + "_diagram"] = quant([x[1] for x in b])
        if a and b:
            assert all(x[0] == y[0] for x, y in zip(a, b))
    return row


if __name__ == "__main__":
    kinds = sys.argv[1:] or ["full", "gaps", "almost", "overlap"]
    specs = sorted([(k, n, r) for k in kinds for n in (3, 5, 7) for r in ((10, 20, 40) if k == "overlap" else (200, 1500))], key=lambda s: -s[2] * s[1])
    env = dict(python=platform.python_version(), machine=platform.processor(), system=platform.system(), workers=6)
    print(env)
    with ProcessPoolExecutor(6) as pool:                       # fewer workers than cores, one process per table
        rows = []
        for r in pool.map(job, specs):
            rows.append(r)
            print({k: ({a: round(b, 2) for a, b in v.items()} if isinstance(v, dict) else round(v, 2) if isinstance(v, float) else v) for k, v in r.items()}, flush=True)
    json.dump(dict(environment=env, rows=rows), open("results/scale.json", "w"), indent=1)
