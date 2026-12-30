"""Staleness-safe evaluation of DMN decision tables: core algorithms.

A table is a finite set of rules over inputs.  The unary tests of one input cut its domain into
finitely many ATOMS on which every test is constant.  A test is then a set of atoms (a bit mask),
a rule is a product of masks, and what is known about stale inputs is a product of masks too (a BOX).
The outcome function is constant on each cell of atoms, so all questions below are finite and exact.

Only the standard library is used.
"""
from __future__ import annotations
import time
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import inf

NO_MATCH = (None,)                 # null, the outcome of an input that no rule covers; output texts are strings, so none equals it


# ---------------------------------------------------------------- domains
class Numeric:
    """Ordered domain cut at the constants of the table.
    Atom 2k is the open gap below cut k (or above the last cut), atom 2k+1 is the point cut k."""

    def __init__(self, cuts, integer=False):
        self.cuts = sorted(set(cuts))
        self.integer = integer
        self.size = 2 * len(self.cuts) + 1
        self.full = (1 << self.size) - 1
        if integer:                                    # drop gaps that contain no integer
            for k in range(1, len(self.cuts)):
                a, b = self.cuts[k - 1], self.cuts[k]
                if a // 1 + 1 >= b:
                    self.full &= ~(1 << (2 * k))

    def atom(self, x):
        k = bisect_left(self.cuts, x)
        return 2 * k + 1 if k < len(self.cuts) and self.cuts[k] == x else 2 * k

    def interval(self, lo, hi, lo_open=False, hi_open=False):
        """Atoms that meet the interval."""
        if lo > hi or (lo == hi and (lo_open or hi_open)):
            return 0
        a = 0 if lo == -inf else self.atom(lo)
        b = self.size - 1 if hi == inf else self.atom(hi)
        if lo_open and a % 2:
            a += 1
        if hi_open and b % 2:
            b -= 1
        if a > b:
            return 0
        return (((1 << (b + 1)) - 1) & ~((1 << a) - 1)) & self.full

    def reach(self, x, atom, down, up):
        """Smallest elapsed time after which [x-down*t, x+up*t] meets the atom (infimum)."""
        k, point = divmod(atom, 2)
        if point:
            lo = hi = self.cuts[k]
        else:
            lo = self.cuts[k - 1] if k else -inf
            hi = self.cuts[k] if k < len(self.cuts) else inf
        if atom == self.atom(x):
            return 0
        if x >= hi:
            return inf if down == 0 else (x - hi) / down
        return inf if up == 0 else (lo - x) / up


class Categorical:
    """Unordered domain.  `other` stands for all values the table does not mention."""

    def __init__(self, values, closed=False):
        self.values = list(dict.fromkeys(values))
        self.index = {v: i for i, v in enumerate(self.values)}
        self.closed = closed
        self.size = len(self.values) + (0 if closed else 1)
        self.full = (1 << self.size) - 1

    def atom(self, x):
        if x in self.index:
            return self.index[x]
        if self.closed:
            raise ValueError(f"{x!r} is not in the domain")
        return len(self.values)

    def of(self, values):
        m = 0
        for v in values:
            m |= 1 << self.atom(v)
        return m


def popcount(m):
    return bin(m).count("1")


def atoms_of(m):
    i = 0
    while m:
        if m & 1:
            yield i
        m >>= 1
        i += 1


# ---------------------------------------------------------------- tables
@dataclass
class Rule:
    tests: tuple            # one mask per input
    output: object


class Table:
    """hit: 'U' unique, 'A' any, 'F' first, 'P' priority, 'C' collect (the set of matching rules' outputs)."""

    def __init__(self, names, domains, rules, hit="U", default=NO_MATCH, priority=None):
        self.names, self.domains, self.rules = list(names), list(domains), list(rules)
        self.hit, self.default, self.priority = hit, default, priority
        self.n = len(self.names)

    def outcome_of(self, matching):
        """Outcome for the ordered list of indices of all matching rules."""
        if not matching:
            return self.default
        outs = [self.rules[j].output for j in matching]
        if self.hit == "F":
            return outs[0]
        if self.hit == "C":
            return tuple(sorted(map(repr, outs)))
        if self.hit == "P":
            return min(outs, key=self.priority.index)
        if self.hit == "U" and len(outs) > 1:
            raise ValueError(f"hit policy U violated by rules {matching}")
        if self.hit == "A" and len(set(outs)) > 1:
            raise ValueError(f"hit policy A violated by rules {matching}")
        return outs[0]

    def eval_atoms(self, cell):
        return self.outcome_of([j for j, r in enumerate(self.rules)
                                if all(r.tests[i] >> cell[i] & 1 for i in range(self.n))])

    def eval(self, x):
        return self.eval_atoms([d.atom(v) for d, v in zip(self.domains, x)])


# ---------------------------------------------------------------- compilation
@dataclass(frozen=True)
class Region:
    box: tuple
    output: object


class Diagram:
    """Reduced ordered decision diagram of a table: one level per input, edges labelled with sets of atoms.
    Equal residual functions share a node.  Works for every hit policy."""

    def __init__(self, t: Table, seconds=None):
        end = seconds and time.perf_counter() + seconds
        self.table, self.n = t, t.n
        memo, ids, self.key = {}, {}, []

        def node(key):
            if key not in ids:
                ids[key] = len(self.key)
                self.key.append(key)
                if end and time.perf_counter() > end:
                    raise TimeoutError(f"stopped after {seconds} s with {len(self.key)} nodes")
            return ids[key]

        def build(i, alive):
            if (i, alive) in memo:
                return memo[i, alive]
            if i == t.n or not alive:
                r = node(("leaf", t.outcome_of(list(alive))))
            else:
                groups = {}
                for a in atoms_of(t.domains[i].full):
                    sub = tuple(j for j in alive if t.rules[j].tests[i] >> a & 1)
                    c = build(i + 1, sub)
                    groups[c] = groups.get(c, 0) | 1 << a
                r = next(iter(groups)) if len(groups) == 1 else \
                    node(("node", i, tuple(sorted((m, c) for c, m in groups.items()))))
            memo[i, alive] = r
            return r

        self.root = build(0, tuple(range(len(t.rules))))
        used, stack = set(), [self.root]
        while stack:
            k = stack.pop()
            if k not in used:
                used.add(k)
                if self.key[k][0] == "node":
                    stack.extend(c for _, c in self.key[k][2])
        self.nodes = len(used)

    def paths(self):
        """Number of disjoint boxes that listing all paths would give, without listing them."""
        memo = {}

        def count(k):
            if k not in memo:
                memo[k] = 1 if self.key[k][0] == "leaf" else sum(count(c) for _, c in self.key[k][2])
            return memo[k]
        return count(self.root)

    def boxes(self):
        out = []

        def walk(k, box):
            key = self.key[k]
            if key[0] == "leaf":
                out.append(Region(tuple(box), key[1]))
                return
            for m, c in key[2]:
                b = list(box)
                b[key[1]] = m
                walk(c, b)
        walk(self.root, [d.full for d in self.table.domains])
        return out

    # -------- questions about a box, answered on the shared nodes
    def _reach(self, box):
        seen, stack = {self.root}, [self.root]
        while stack:
            key = self.key[stack.pop()]
            if key[0] == "node":
                for m, c in key[2]:
                    if m & box[key[1]] and c not in seen:
                        seen.add(c)
                        stack.append(c)
        return seen

    def outcomes(self, box):
        return {self.key[k][1] for k in self._reach(box) if self.key[k][0] == "leaf"}

    def essential(self, box):
        """i is essential iff two children of a reachable node of level i, taken with atoms of the box, lead to
        different outcomes for some common choice of the later inputs.  The search visits pairs of nodes."""
        reach, res = self._reach(box), set()
        bad = {}                                       # pair of nodes -> can they differ on the box?

        def differ(u, v):
            if u == v:
                return False
            pair = (u, v) if u < v else (v, u)
            if pair in bad:
                return bad[pair]
            ku, kv = self.key[u], self.key[v]
            if ku[0] == kv[0] == "leaf":
                r = ku[1] != kv[1]
            else:
                lu = ku[1] if ku[0] == "node" else self.n
                lv = kv[1] if kv[0] == "node" else self.n
                if lu < lv:
                    r = any(m & box[lu] and differ(c, v) for m, c in ku[2])
                elif lv < lu:
                    r = any(m & box[lv] and differ(u, c) for m, c in kv[2])
                else:
                    r = any(m & w & box[lu] and differ(c, d) for m, c in ku[2] for w, d in kv[2])
            bad[pair] = r
            return r

        for k in reach:
            key = self.key[k]
            if key[0] == "node" and key[1] not in res:
                kids = [c for m, c in key[2] if m & box[key[1]]]
                if any(differ(a, b) for x, a in enumerate(kids) for b in kids[:x]):
                    res.add(key[1])
        return res


def compile_table(t: Table):
    """Disjoint boxes that cover the whole domain, each with one outcome: the paths of the diagram."""
    d = Diagram(t)
    return Compiled(t, d.boxes(), d.nodes)


class Compiled:
    def __init__(self, table, regions, diagram_nodes):
        self.table, self.regions, self.nodes = table, regions, diagram_nodes
        self.n = table.n

    # -------- questions about a box (what may be true now)
    def met(self, box):
        return [r for r in self.regions if all(a & b for a, b in zip(r.box, box))]

    def outcomes(self, box):
        return {r.output for r in self.met(box)}

    def is_safe(self, box):
        """The outcome is the same for every value in the box."""
        if not all(box):
            raise ValueError("a box side is empty: the assumptions about this input contradict each other")
        first = None
        for r in self.regions:
            if all(a & b for a, b in zip(r.box, box)):
                if first is None:
                    first = r
                elif r.output != first.output:
                    return False
        return True

    def essential(self, box):
        """Inputs on which the outcome depends within the box.
        i is essential iff two met regions with different outcomes overlap in every input but i."""
        met = self.met(box)
        res = 0
        cut = [tuple(a & b for a, b in zip(r.box, box)) for r in met]
        for p in range(len(met)):
            for q in range(p):
                if met[p].output == met[q].output:
                    continue
                miss = -1
                for i in range(self.n):
                    if not cut[p][i] & cut[q][i]:
                        if miss >= 0:
                            miss = -2
                            break
                        miss = i
                if miss >= 0:
                    res |= 1 << miss
        return {i for i in range(self.n) if res >> i & 1}

    # -------- lifetime of an outcome
    def lifetime(self, x, reach):
        """Largest T such that the outcome cannot change before T, for envelopes that grow with time.
        reach(i, mask) is the first time at which input i can take a value of the mask."""
        o = self.table.eval(x)
        best = inf
        for r in self.regions:
            if r.output == o:
                continue
            t = 0
            for i in range(self.n):
                if r.box[i] == self.table.domains[i].full:
                    continue
                t = max(t, reach(i, r.box[i]))
                if t >= best:
                    break
            best = min(best, t)
        return best


# ---------------------------------------------------------------- brute force, for tests only
def brute_outcomes(t: Table, box):
    return {t.eval_atoms(c) for c in product(*[list(atoms_of(m)) for m in box])}


def brute_essential(t: Table, box):
    cells = [list(atoms_of(m)) for m in box]
    res = set()
    for i in range(t.n):
        others = [cells[k] for k in range(t.n) if k != i]
        for rest in product(*others):
            seen = {t.eval_atoms(rest[:i] + (a,) + rest[i:]) for a in cells[i]}
            if len(seen) > 1:
                res.add(i)
                break
    return res


def brute_valid_sets(t: Table, box):
    """All sets S such that knowing the inputs in S fixes the outcome, whatever their values are."""
    cells = [list(atoms_of(m)) for m in box]
    f = {c: t.eval_atoms(c) for c in product(*cells)}
    good = []
    for s in range(1 << t.n):
        seen, ok = {}, True
        for c, o in f.items():
            k = tuple(c[i] for i in range(t.n) if s >> i & 1)
            if seen.setdefault(k, o) != o:
                ok = False
                break
        if ok:
            good.append(frozenset(i for i in range(t.n) if s >> i & 1))
    return good


def as_fraction(x):
    return Fraction(str(x))
