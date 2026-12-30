"""The lending example of the DMN standard, as published in the DMN TCK (TestExamples/lending1/lending1.dmn).

usage: python lending.py <lending1.dmn>
Tables are read from the file.  The affordability calculation is an expression:
    disposable income * factor(risk category) > instalment
With burden = instalment / disposable income (infinite if disposable income is not positive) this is
burden < factor, so it becomes a table over the risk category and the free input burden.
"""
import json
import random
import sys
import time
from fractions import Fraction as Fr
from itertools import product

import numpy as np
from lxml import etree

from core import NO_MATCH, Categorical, Numeric, Rule, Table, atoms_of, popcount
from dmn_read import literal, local, read_table
from drg import DRG

FREE = ["Age", "Marital status", "Employment status", "Existing customer", "Burden", "Credit score", "Bankrupt"]


def describe(d, a):
    """Text for an atom."""
    if not isinstance(d, Numeric):
        return str(d.values[a])
    k, point = divmod(a, 2)
    c = [str(x) for x in d.cuts]
    return c[k] if point else f"< {c[0]}" if k == 0 else f"> {c[-1]}" if k == len(c) else f"{c[k - 1]}..{c[k]}"


def value(o):
    if o == NO_MATCH:
        return "<null>"
    if o[0] == "agg":
        return o[1]
    v = literal(o[0]) if isinstance(o[0], str) else o[0]
    return v


def accept_null(t, src):
    """Columns fed by another table may receive null, which satisfies only '-'."""
    for k, x in enumerate(src):
        d = t.domains[k]
        if x[0] == "node" and isinstance(d, Categorical) and d.closed:
            old = d.full
            new = Categorical(d.values + ["<null>"], closed=True)
            for r in t.rules:
                if r.tests[k] == old:
                    r.tests = r.tests[:k] + (new.full,) + r.tests[k + 1:]
            t.domains[k] = new
    return t, src


def load(path):
    t = {}
    for e in etree.parse(str(path), etree.XMLParser(resolve_entities=False, no_network=True)).getroot():
        if local(e) in ("decision", "businessKnowledgeModel"):
            for d in e.iter():
                if local(d) == "decisionTable":
                    t[e.get("name")] = read_table(d)
    factor = t["Credit Contingency Factor Table"]
    cats = factor.domains[0]
    fs = {r.output[0]: r.tests[0] for r in factor.rules}
    burden = Numeric([Fr(x) for x in fs])
    aff = Table(["Risk category", "Burden"], [cats, burden],
                [Rule((m, burden.interval(-float("inf"), Fr(x), hi_open=True)), ("true",)) for x, m in fs.items()],
                "U", default=("false",))
    ars, pre, post = (t[k] for k in ("Application Risk Score Model", "Pre-bureau Risk Category Table",
                                     "Post-bureau Risk Category Table"))
    call, elig, strat, rout = (t[k] for k in ("Bureau Call Type Table", "Eligibility Rules", "Strategy", "Routing Rules"))
    age = Numeric(sorted(set(ars.domains[0].cuts) | set(elig.domains[2].cuts)), integer=True)
    age.full &= age.interval(18, 120)      # allowed values of Age in the model
    score = Numeric(sorted(set(post.domains[2].cuts) | set(rout.domains[3].cuts)), integer=True)
    yes = Categorical([True, False], closed=True)
    dom = [age, Categorical(["S", "M"], closed=True),
           Categorical(["UNEMPLOYED", "EMPLOYED", "SELF-EMPLOYED", "STUDENT"], closed=True), yes, burden, score, yes]
    N = accept_null
    a = (ars, [("free", 0), ("free", 1), ("free", 2)])
    routing = DRG(dom, [a, N(post, [("free", 3), ("node", 0), ("free", 5)]), N(aff, [("node", 1), ("free", 4)]),
                        N(rout, [("node", 1), ("node", 2), ("free", 6), ("free", 5)])], value)
    strategy = DRG(dom, [a, N(pre, [("free", 3), ("node", 0)]), N(aff, [("node", 1), ("free", 4)]),
                         N(elig, [("node", 1), ("node", 2), ("free", 0)]), N(call, [("node", 1)]),
                         N(strat, [("node", 3), ("node", 4)])], value)
    return {"Strategy (before credit bureau)": (strategy, [0, 1, 2, 3, 4]),
            "Routing (after credit bureau)": (routing, [0, 1, 2, 3, 4, 5, 6])}


def backward(g, box):
    """A stronger table-by-table analysis without pairs.  Forward: the set of possible outcomes of every table, each
    table taken alone.  Backward from the top: an intermediate outcome is needed only if the table above depends
    on it within these sets.  Free inputs of needed tables on which the table depends are read.  Sound."""
    from core import Table
    sets, need = [], []
    for (t, src), mp in zip(g.nodes, g.maps):
        side = [sorted({mp[k][a] for a in atoms_of(box[s[1]])} if s[0] == "free" else
                       {t.domains[k].atom(g.value(o)) for o in sets[s[1]]}) for k, s in enumerate(src)]
        f = {c: t.eval_atoms(c) for c in product(*side)}
        sets.append(set(f.values()))
        need.append({k for k in range(len(src)) if len({(c[:k] + c[k + 1:], o) for c, o in f.items()}) >
                     len({c[:k] + c[k + 1:] for c in f})})
    read, todo = set(), [len(g.nodes) - 1]
    while todo:
        j = todo.pop()
        for k in need[j]:
            kind, i = g.nodes[j][1][k]
            read.add(i) if kind == "free" else todo.append(i)
    return read


def study(name, g, used, rng):
    cells = [list(atoms_of(d.full)) for d in g.domains]
    for i in range(g.n):
        if i not in used:
            cells[i] = cells[i][:1]
    shape = [len(c) for c in cells]
    codes = [dict() for _ in g.nodes]
    F = np.zeros([len(g.nodes)] + shape, dtype=np.int8)
    for idx in product(*map(range, shape)):
        for j, o in enumerate(g.run([cells[i][k] for i, k in enumerate(idx)])):
            F[(j,) + idx] = codes[j].setdefault(o, len(codes[j]))
    top = F[-1]
    res = dict(decision=name, tables=len(g.nodes), inputs=len(used), cells=int(top.size),
               outcomes={str(value(o)): float((top == c).mean()) for o, c in codes[-1].items()}, unknown={})
    print("\n" + name, "| tables", res["tables"], "inputs", res["inputs"], "cells", res["cells"], res["outcomes"])
    const = lambda A, ax: (A.max(axis=ax) == A.min(axis=ax))
    # one input unknown, all others known
    tot = np.zeros(4)
    rng2 = random.Random(10)
    for i in used:
        final = const(top, i).mean()
        bw = np.mean([not backward(g, tuple(sum(1 << a for a in cells[k]) if k == i else 1 << cells[k][rng2.randrange(shape[k])] for k in range(g.n)))
                      for _ in range(1500)])
        every = np.logical_and.reduce([const(F[j], i) for j in range(len(g.nodes))]).mean()
        res["unknown"][FREE[i]] = dict(final=float(final), every_table=float(every), backward=float(bw))
        tot += [final, every, 1, bw]
        print(f"  {FREE[i]:18} unknown: final decision certain {100 * final:5.1f}%   all tables certain {100 * every:5.1f}%")
    res["mean_final"], res["mean_every_table"] = tot[0] / tot[2], tot[1] / tot[2]
    res["mean_backward"] = tot[3] / tot[2]
    print("  mean", res["mean_final"], res["mean_every_table"], "backward", res["mean_backward"])
    # several inputs unknown: how many must be read
    count = dict(boxes=0, stale=0, exact=0, propagated=0, tables=0, backward=0, safe=0, safe_propagated=0, safe_tables=0, safe_backward=0, differ=0)
    cases = []
    ms = []
    for _ in range(4000):
        pt = [rng.randrange(k) for k in shape]
        stale = [i for i in used if rng.random() < .5]
        if not stale:
            continue
        sl = tuple(slice(None) if i in stale else slice(pt[i], pt[i] + 1) for i in range(g.n))
        sub = F[(slice(None),) + sl]
        ess = {i for i in stale if not const(sub[-1], i).all()}
        # table by table: an input is read if it can change the outcome of any table
        tab = {i for i in stale if any(not const(sub[j], i).all() for j in range(len(g.nodes)))}
        box = tuple(sum(1 << a for a in cells[i]) if i in stale else 1 << cells[i][pt[i]] for i in range(g.n))
        t0 = time.perf_counter()
        hat = g.essential(box)
        ms.append(1000 * (time.perf_counter() - t0))
        back = backward(g, box)
        assert ess <= hat and ess <= back <= tab
        if ess != hat:
            cases.append(dict(unknown=[FREE[i] for i in stale], known={FREE[i]: describe(g.domains[i], cells[i][pt[i]]) for i in used if i not in stale},
                              essential=[FREE[i] for i in sorted(ess)], propagated=[FREE[i] for i in sorted(hat)]))
        count["boxes"] += 1
        for k, v in (("stale", stale), ("exact", ess), ("propagated", hat), ("tables", tab), ("backward", back)):
            count[k] += len(v)
        count["safe"] += not ess
        count["safe_propagated"] += not hat
        count["safe_tables"] += not tab
        count["safe_backward"] += not back
        count["differ"] += ess != hat
    res["several"], res["propagation_not_exact"] = count, cases
    res["propagation_ms"] = dict(median=float(np.median(ms)), max=max(ms))
    print("  propagation ms", res["propagation_ms"])
    b = count["boxes"]
    print("  several unknown, boxes", b, {k: round(v / b, 3) for k, v in count.items() if k != "boxes"})
    return res


if __name__ == "__main__":
    rng = random.Random(9)
    out = [study(k, g, used, rng) for k, (g, used) in load(sys.argv[1]).items()]
    json.dump(out, open("results/lending.json", "w"), indent=1)
