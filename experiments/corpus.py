"""Study of public DMN tables: how often is one unknown input harmless?

usage: python corpus.py <folder with cloned repositories>
For every distinct table and every cell of its input space (uniform over atoms) we let one input be
completely unknown and ask whether the outcome is still settled.
  exact  the outcome is the same for every value of that input (this paper)
  row    some matching rule has '-' in that column and the hit policy makes this enough (reading the row)
"""
import collections
import hashlib
import json
import random
import statistics as st
import sys
import time
from math import prod
from pathlib import Path

from core import Diagram, Numeric, Table, Rule, atoms_of, compile_table, popcount
from dmn_read import NO_MATCH, VIOLATION, constant, tables_in

CELL_LIMIT = 4000                       # above this, sample cells


def signature(t):
    return hashlib.sha256(repr((t.hit, [(d.__class__.__name__, d.full, getattr(d, "cuts", None) or
                          getattr(d, "values", None)) for d in t.domains],
                          [(r.tests, r.output) for r in t.rules], t.default)).encode()).hexdigest()


def cells(t, rng):
    ax = [list(atoms_of(d.full)) for d in t.domains]
    n = prod(map(len, ax))
    if n <= CELL_LIMIT:
        out = [[]]
        for a in ax:
            out = [c + [v] for c in out for v in a]
        return out, n
    return [[rng.choice(a) for a in ax] for _ in range(CELL_LIMIT)], n


def classes(t, i):
    """Atoms of input i that lead to the same function of the other inputs, one representative per class.
    Unlike the atoms, these classes do not change if a table gets unnecessary extra cuts."""
    p = [i] + [k for k in range(t.n) if k != i]
    q = Table([t.names[k] for k in p], [t.domains[k] for k in p], [Rule(tuple(r.tests[k] for k in p), r.output) for r in t.rules], t.hit)
    q.outcome_of = t.outcome_of
    d = Diagram(q)
    key = d.key[d.root]
    if key[0] == "leaf" or key[1] != 0:
        return [next(atoms_of(t.domains[i].full))]
    return [next(atoms_of(m)) for m, _ in key[2]]


def share(t, c, cs):
    """How often is the outcome certain if one input is unknown, over the given cells?"""
    good = pairs = 0
    for cell in cs:
        for i in range(t.n):
            if popcount(t.domains[i].full) > 1:
                pairs += 1
                box = [1 << a for a in cell]
                box[i] = t.domains[i].full
                good += c.is_safe(box)
    return good / pairs if pairs else None


def grid(ax, rng):
    n = prod(map(len, ax))
    if n > CELL_LIMIT:
        return [[rng.choice(a) for a in ax] for _ in range(CELL_LIMIT)]
    out = [[]]
    for a in ax:
        out = [c + [v] for c in out for v in a]
    return out


def main(folder):
    rng = random.Random(7)
    seen, why = {}, collections.Counter()
    files = total = 0
    for f in sorted(Path(folder).rglob("*.dmn")):
        files += 1
        repo = f.relative_to(folder).parts[0]
        try:
            for name, t, reason in tables_in(f):
                total += 1
                if t is None:
                    why[reason] += 1
                    continue
                seen.setdefault(signature(t), (repo, name, t))
        except Exception as e:                      # file is not well-formed XML
            why["file: " + type(e).__name__] += 1
    rows = []
    for repo, name, t in seen.values():
        numeric = sum(isinstance(d, Numeric) for d in t.domains)
        t0 = time.perf_counter()
        c = compile_table(t)
        ms = 1000 * (time.perf_counter() - t0)
        cs, n = cells(t, rng)
        exact = row = pairs = 0
        for cell in cs:
            match = [r for r in t.rules if all(r.tests[i] >> cell[i] & 1 for i in range(t.n))]
            for i in range(t.n):
                if popcount(t.domains[i].full) < 2:
                    continue
                pairs += 1
                box = [1 << a for a in cell]
                box[i] = t.domains[i].full
                exact += c.is_safe(box)
                row += t.hit in "UA" and any(r.tests[i] == t.domains[i].full for r in match)
        rows.append(dict(repo=repo, name=name, hit=t.hit, inputs=t.n, numeric=numeric, rules=len(t.rules),
                         regions=len(c.regions), nodes=c.nodes, cells=n, compile_ms=ms, pairs=pairs, exact=exact, row=row,
                         outcomes=len({r.output for r in c.regions}),
                         violation=any(r.output == VIOLATION for r in c.regions), constant=all(constant(r.output) for r in t.rules),
                         gap=any(r.output == NO_MATCH for r in c.regions),
                         repeated_input=len(set(t.names)) < t.n,
                         merged=share(t, c, grid([classes(t, i) for i in range(t.n)], random.Random(1)))
                         if numeric and t.n > 1 and len(t.rules) > 1 else None))
    json.dump(dict(files=files, tables=total, unsupported=dict(why), distinct=len(rows), rows=rows),
              open("results/corpus.json", "w"), indent=1)

    print("files", files, "tables", total, "read", total - sum(v for k, v in why.items() if not k.startswith("file")),
          "distinct", len(rows))
    print(dict(why))
    steps, g = [("distinct", len(rows))], rows
    for what, ok in (("a numeric input", lambda r: r["numeric"]), ("two inputs", lambda r: r["inputs"] >= 2),
                     ("two rules", lambda r: r["rules"] >= 2), ("two outcomes", lambda r: r["outcomes"] >= 2 and r["pairs"])):
        g = [r for r in g if ok(r)]
        steps.append((what, len(g)))
    print("steps", steps)
    print("rules max", max(r["rules"] for r in rows), "regions max", max(r["regions"] for r in rows),
          "compile ms median %.2f max %.1f" % (st.median(r["compile_ms"] for r in rows), max(r["compile_ms"] for r in rows)))
    summarise(rows)


def summarise(rows):
    """Main sample: the tables inside the model of the paper (hit policy never violated, constant outputs, no input
    twice).  All: also the others, as a sensitivity check.  -> printed tables, results/corpus_summary.json"""
    every = [r for r in rows if r["numeric"] and r["inputs"] >= 2 and r["rules"] >= 2 and r["outcomes"] >= 2 and r["pairs"]]
    main_sample = [r for r in every if r["constant"] and not r["violation"] and not r["repeated_input"]]
    x = lambda r: r["exact"] / r["pairs"]
    ms = lambda g, f=x: dict(tables=len(g), mean=st.mean(map(f, g)), median=st.median(map(f, g))) if g else dict(tables=0)
    out = {}
    for what, sel in (("main", main_sample), ("all", every)):
        ua = [r for r in sel if r["hit"] in "UA"]
        o = dict(exact=ms(sel), half_or_more=sum(x(r) >= .5 for r in sel), never=sum(x(r) == 0 for r in sel), merged=ms(sel, lambda r: r["merged"]),
                 unique_any=dict(exact=ms(ua), row=ms(ua, lambda r: r["row"] / r["pairs"])),
                 median_rules=st.median(r["rules"] for r in sel), max_rules=max(r["rules"] for r in sel),
                 repo={v: dict(only=ms([r for r in sel if r["repo"] == v]), without=ms([r for r in sel if r["repo"] != v])) for v in sorted({r["repo"] for r in sel})},
                 hit={v: ms([r for r in sel if r["hit"] == v]) for v in sorted({r["hit"] for r in sel})},
                 hits={n: ms([r for r in sel if r["hit"] in v]) for n, v in (("rule or output order", ("R", "O")), ("collect", tuple({r["hit"] for r in sel} - set("UAFPRO"))))},
                 rules={f"{lo}-{hi}": ms([r for r in sel if lo <= r["rules"] <= hi]) for lo, hi in ((2, 3), (4, 6), (7, 20), (21, 10 ** 9))})
        out[what] = o
        for k, v in o.items():
            print(what, k, json.dumps(v, default=float)[:1500])
    v = [r for r in every if r["violation"]]
    out["left_out"] = dict(violated=ms(v), not_constant=ms([r for r in every if not r["constant"]]), repeated_input=ms([r for r in every if r["repeated_input"]]))
    print("left out", out["left_out"])
    json.dump(out, open("results/corpus_summary.json", "w"), indent=1)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        main(sys.argv[1])
    else:                                            # only the summary, from the stored rows
        summarise(json.load(open("results/corpus.json"))["rows"])
