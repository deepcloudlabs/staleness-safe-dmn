"""Decision requirements graphs (DRGs): several tables that feed one top decision.

Pair propagation.  To test whether free input i matters in a box, every node carries the set of pairs
(value at p, value at q) for points p, q of the box that differ only in i.  Free inputs other than i
start with equal pairs, input i with all pairs.  A table combines the pairs of its inputs as if they
were independent.  Some unequal pair at the top <=> i may be essential.  Sound for every DRG, exact for
trees (every free input and every intermediate result is used in one place).
"""
import json
import random
import sys
from itertools import product
from math import prod

from core import Categorical, Numeric, atoms_of, popcount
from unique_direct import cut, volume


class DRG:
    """domains: of the free inputs.  nodes: (table, sources) in topological order, the last one is the top.
    A source is ('free', i) or ('node', j).  value(output) turns an output into a value for the next table."""

    def __init__(self, domains, nodes, value=lambda o: o):
        self.domains, self.nodes, self.value = domains, nodes, value
        self.n = len(domains)
        self.maps = [[self._free_map(domains[s[1]], t.domains[k]) if s[0] == "free" else None
                      for k, s in enumerate(src)] for t, src in nodes]

    @staticmethod
    def _free_map(d, td):
        """atom of the DRG-level domain -> atom of the table column (the DRG domain has all cuts)."""
        out = {}
        for a in atoms_of(d.full):
            if isinstance(d, Numeric):
                k, point = divmod(a, 2)
                if point:
                    x = d.cuts[k]
                elif not d.cuts:
                    x = 0
                elif k == 0:
                    x = d.cuts[0] - 1
                elif k == len(d.cuts):
                    x = d.cuts[-1] + 1
                else:
                    x = (d.cuts[k - 1] + d.cuts[k]) / 2
                out[a] = td.atom(x)
            else:
                out[a] = td.atom(d.values[a]) if a < len(d.values) else len(td.values)
        return out

    def run(self, cell):
        """Outcomes of all nodes for one cell of free atoms."""
        res = []
        for (t, src), mp in zip(self.nodes, self.maps):
            res.append(t.eval_atoms([mp[k][cell[s[1]]] if s[0] == "free" else t.domains[k].atom(self.value(res[s[1]]))
                                     for k, s in enumerate(src)]))
        return res

    def is_tree(self):
        used, todo, seen = [], [len(self.nodes) - 1], 0
        while todo:
            for s in self.nodes[todo.pop()][1]:
                used.append(s)
                if s[0] == "node":
                    todo.append(s[1])
        return len(used) == len(set(used))

    def pairs(self, box, i, direct=False):
        """Propagated pairs of every node when only free input i may change."""
        out = []
        for (t, src), mp in zip(self.nodes, self.maps):
            rel = []
            for k, s in enumerate(src):
                if s[0] == "node":
                    f = lambda o: t.domains[k].atom(self.value(o))
                    rel.append({(f(a), f(b)) for a, b in out[s[1]]})
                else:
                    at = {mp[k][a] for a in atoms_of(box[s[1]])}
                    rel.append(set(product(at, at)) if s[1] == i else {(a, a) for a in at})
            out.append(unique_pairs(t, rel) if direct and t.hit == "U" else all_pairs(t, rel))
        return out

    def essential(self, box, direct=False):
        return {i for i in range(self.n) if popcount(box[i]) > 1
                and any(a != b for a, b in self.pairs(box, i, direct)[-1])}


def all_pairs(t, rel):
    memo = {}

    def ev(c):
        if c not in memo:
            memo[c] = t.eval_atoms(c)
        return memo[c]
    return {(ev(tuple(p[0] for p in c)), ev(tuple(p[1] for p in c))) for c in product(*rel)}


def unique_pairs(t, rel):
    """The same set in polynomial time for a Unique table: rules and gaps instead of cells."""
    left = tuple(sum(1 << a for a in {p[0] for p in r}) for r in rel)
    rules = [r for r in t.rules if cut(r.tests, left)]

    def gap(box):
        return sum(volume(c) for r in t.rules if (c := cut(r.tests, box))) < volume(box)

    out = {(t.default, t.default)} if gap(left) else set()
    for r in rules:
        img = tuple(sum(1 << b for b in {b for a, b in q if m >> a & 1}) for q, m in zip(rel, r.tests))
        if gap(img):                         # relations are symmetric
            out |= {(r.output, t.default), (t.default, r.output)}
        out |= {(r.output, s.output) for s in rules if cut(img, s.tests)}
    return out


# ------------------------------------------------------------------ exhaustive check on random graphs
def random_drg(rng, hits):
    from core import Rule, Table
    from test_core import random_mask
    n = rng.randint(2, 5)
    doms = [Categorical("abc"[:rng.randint(2, 3)], closed=True) if rng.random() < .4 else
            Numeric(rng.sample(range(10), rng.randint(1, 2))) for _ in range(n)]
    out = Categorical("XYZ")
    free, nodes, unused = list(range(n)), [], []
    m = rng.randint(2, 4)
    share = rng.random() < .5
    rng.shuffle(free)
    for j in range(m):
        src = []
        for _ in range(rng.randint(1, 3)):
            if unused and rng.random() < .5:
                src.append(("node", unused.pop()))
            elif free:
                src.append(("free", free.pop()))
        if j == m - 1:
            src += [("node", u) for u in unused]
        if share or not src:
            src.append(rng.choice([("free", rng.randrange(n))] + [("node", u) for u in range(j)]))
        src = list(dict.fromkeys(src))
        td = [doms[s[1]] if s[0] == "free" else out for s in src]
        hit, rules = rng.choice(hits), []
        for _ in range(rng.randint(1, 5)):
            tests = tuple(random_mask(rng, d) for d in td)
            if hit == "U" and any(cut(tests, r.tests) for r in rules):
                continue
            rules.append(Rule(tests, rng.choice("XYZ")))
        nodes.append((Table([str(s) for s in src], td, rules, hit, default=rng.choice("XYZW"), priority=list("XYZ")), src))
        unused.append(j)
    return DRG(doms, nodes)


def main(runs=5000, seed=4):
    from test_core import random_mask
    rng = random.Random(seed)
    s = dict(graphs=0, trees=0, boxes=0, tree_boxes=0, equal=0, larger=0, unique_direct=0)
    while s["graphs"] < runs:
        g = random_drg(rng, "U" if s["graphs"] % 2 else "UFP")
        if prod(popcount(d.full) for d in g.domains) > 1500:
            continue
        s["graphs"] += 1
        tree = g.is_tree()
        s["trees"] += tree
        f = {c: g.run(c)[-1] for c in product(*[list(atoms_of(d.full)) for d in g.domains])}
        for _ in range(3):
            box = tuple(random_mask(rng, d) for d in g.domains)
            cells = [list(atoms_of(m)) for m in box]
            ess = set()
            for i in range(g.n):
                for rest in product(*(cells[:i] + cells[i + 1:])):
                    if len({f[rest[:i] + (a,) + rest[i:]] for a in cells[i]}) > 1:
                        ess.add(i)
                        break
            hat = g.essential(box)
            assert ess <= hat                                  # sound for every graph
            assert not tree or ess == hat                      # exact for trees
            if all(t.hit == "U" for t, _ in g.nodes):
                for i in range(g.n):
                    assert g.pairs(box, i) == g.pairs(box, i, direct=True)
                s["unique_direct"] += 1
            s["boxes"] += 1
            s["tree_boxes"] += tree
            s["equal"] += ess == hat
            s["larger"] += ess != hat
    return s


if __name__ == "__main__":
    s = main(int(sys.argv[1]) if len(sys.argv) > 1 else 5000)
    print(json.dumps(s, indent=1))
    json.dump(s, open("results/drg_check.json", "w"), indent=1)
