"""Reads decision tables from .dmn files into core.Table.

Supported cells are the S-FEEL unary tests on literals: '-', comparisons, ranges, lists, not(...),
strings, booleans, numbers.  Tables with anything else are reported as unsupported, with the reason.
"""
import re
from fractions import Fraction
from math import inf

from lxml import etree

from core import NO_MATCH, Categorical, Numeric, Rule, Table

HIT = {"UNIQUE": "U", "ANY": "A", "FIRST": "F", "PRIORITY": "P", "COLLECT": "C",
       "RULE ORDER": "R", "OUTPUT ORDER": "O"}
VIOLATION = ("<hit policy violated>",)
NUM = r"[-+]?(?:\d+(?:\.\d+)?|\.\d+)"


class Unsupported(Exception):
    pass


def split_list(s):
    parts, depth, quote, cur = [], 0, False, ""
    for ch in s:
        if ch == '"':
            quote = not quote
        elif not quote and ch in "([":
            depth += 1
        elif not quote and ch in ")]":
            depth -= 1
        if ch == "," and not quote and depth <= 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    return [p.strip() for p in parts + [cur]]


def literal(s):
    s = s.strip()
    if re.fullmatch(NUM, s):
        return Fraction(s)
    if re.fullmatch(r'"[^"]*"', s):
        return s[1:-1]
    if s in ("true", "false"):
        return s == "true"
    raise Unsupported("expression in a cell")


def parse_test(s):
    """-> (negated, [('any',) | ('eq', v) | ('iv', lo, hi, lo_open, hi_open)])"""
    s = (s or "").strip()
    if s in ("", "-"):
        return False, [("any",)]
    m = re.fullmatch(r"not\s*\((.*)\)", s, re.S)
    if m:
        neg, tests = parse_test(m.group(1))
        if neg:
            raise Unsupported("nested not")
        return True, tests
    out = []
    for p in split_list(s):
        m = re.fullmatch(r"(<=|>=|<|>|=)\s*(.+)", p, re.S)
        if m:
            v = literal(m.group(2))
            if m.group(1) == "=":
                out.append(("eq", v))
            elif not isinstance(v, Fraction):
                raise Unsupported("comparison with a non-number")
            else:
                out.append({"<": ("iv", -inf, v, False, True), "<=": ("iv", -inf, v, False, False),
                            ">": ("iv", v, inf, True, False), ">=": ("iv", v, inf, False, False)}[m.group(1)])
            continue
        m = re.fullmatch(r"([\[\](])\s*(.+?)\s*\.\.\s*(.+?)\s*([\[\])])", p, re.S)
        if m:
            lo, hi = literal(m.group(2)), literal(m.group(3))
            if not (isinstance(lo, Fraction) and isinstance(hi, Fraction)):
                raise Unsupported("range of non-numbers")
            out.append(("iv", lo, hi, m.group(1) != "[", m.group(4) != "]"))
            continue
        out.append(("eq", literal(p)))
    return False, out


def local(e):
    return etree.QName(e).localname if isinstance(e.tag, str) else ""


def kids(e, name):
    return [c for c in e if local(c) == name]


def text(e):
    t = [c for c in e if local(c) == "text"] if e is not None else []
    return (t[0].text or "").strip() if t else ""


def read_table(dt, max_rules=2000):
    hp = dt.get("hitPolicy", "UNIQUE").upper()
    if hp not in HIT:
        raise Unsupported("unknown hit policy")
    hit, agg = HIT[hp], dt.get("aggregation")
    ins, outs, rules = kids(dt, "input"), kids(dt, "output"), kids(dt, "rule")
    if not ins or not rules:
        raise Unsupported("no inputs or no rules")
    if len(rules) > max_rules:
        raise Unsupported("too many rules")
    cells = []
    for r in rules:
        e = [parse_test(text(c)) for c in kids(r, "inputEntry")]
        if len(e) != len(ins):
            raise Unsupported("malformed rule")
        cells.append(e)
    names, doms, allowed = [], [], []
    for i, inp in enumerate(ins):
        ex = kids(inp, "inputExpression")
        names.append(text(ex[0]) if ex else inp.get("label") or f"input{i}")
        vals = kids(inp, "inputValues")
        legal = parse_test(text(vals[0])) if vals else (False, [("any",)])
        lits = [v for row in cells + [[None] * i + [legal]] if row[i]
                for t in row[i][1] for v in t[1:3] if t[0] != "any" and v not in (inf, -inf)]
        kinds = {type(v) for v in lits}
        if not kinds:
            doms.append(Categorical([]))
        elif kinds == {Fraction}:
            doms.append(Numeric(lits))
        elif kinds == {bool}:
            doms.append(Categorical([True, False], closed=True))
        elif kinds == {str}:
            closed = legal[1][0] != ("any",) and not legal[0]
            doms.append(Categorical(lits, closed=closed))
        else:
            raise Unsupported("mixed types in one column")
        allowed.append(legal)

    def mask(d, test):
        neg, tests = test
        m = 0
        for t in tests:
            if t[0] == "any":
                m |= d.full
            elif t[0] == "eq":
                m |= 1 << d.atom(t[1])
            else:
                m |= d.interval(*t[1:])
        return d.full & ~m if neg else d.full & m

    for d, legal in zip(doms, allowed):
        d.full = mask(d, legal) or d.full
    rs = [Rule(tuple(mask(d, c) for d, c in zip(doms, row)),
               tuple(" ".join(text(o).split()) for o in kids(r, "outputEntry")))
          for r, row in zip(rules, cells)]
    default = [text(kids(o, "defaultOutputEntry")[0]) if kids(o, "defaultOutputEntry") else None for o in outs]
    t = Table(names, doms, rs, hit, NO_MATCH if None in default or not default else tuple(default))
    if agg:
        t.hit = "C" + agg.upper()
    if hit in "PO":
        order = []
        for o in outs:
            v = kids(o, "outputValues")
            order.append([" ".join(x.split()) for x in split_list(text(v[0]))] if v else None)
        if any(o is None for o in order):
            raise Unsupported("priority without an output order")
        try:
            t.rank = {r.output: tuple(o.index(x) for o, x in zip(order, r.output)) for r in rs}
        except ValueError:
            raise Unsupported("output outside the output order")
    return DmnTable.of(t)


def constant(o):
    """Is every component of an output a literal?  Other outputs are kept as text and not evaluated."""
    try:
        return all(x in ("", "-", "null") or literal(x) is not None for x in o)
    except Unsupported:
        return False


class DmnTable(Table):
    @classmethod
    def of(cls, t):
        t.__class__ = cls
        if t.hit in ("CSUM", "CMIN", "CMAX"):
            try:
                t.num = [Fraction(r.output[0]) for r in t.rules]
            except (ValueError, IndexError, ZeroDivisionError):
                raise Unsupported("aggregation of an expression")
        return t

    def outcome_of(self, m):
        o = self._outcome(m)
        return NO_MATCH if o == ("null",) else o          # an explicit null is the null of a missing rule

    def _outcome(self, m):
        if not m:
            return self.default
        o = [self.rules[j].output for j in m]
        h = self.hit
        if h == "U":
            return o[0] if len(o) == 1 else VIOLATION
        if h == "A":
            return o[0] if len(set(o)) == 1 else VIOLATION
        if h == "F":
            return o[0]
        if h == "P":
            return min(o, key=self.rank.get)
        if h == "O":
            return ("list", *sorted(o, key=self.rank.get))
        if h == "R":
            return ("list", *o)
        if h == "C":
            return ("bag", *sorted(o))
        if h == "CCOUNT":
            return ("agg", len(o))
        v = [self.num[j] for j in m]
        return ("agg", {"CSUM": sum, "CMIN": min, "CMAX": max}[h](v))


def tables_in(path):
    """Yields (name, table or None, reason)."""
    root = etree.parse(str(path), etree.XMLParser(resolve_entities=False, no_network=True, huge_tree=True)).getroot()
    for dt in root.iter():
        if local(dt) != "decisionTable":
            continue
        up = dt.getparent()
        name = (up.get("name") or up.get("id") or "?") if up is not None else "?"
        try:
            yield name, read_table(dt), ""
        except Unsupported as e:
            yield name, None, str(e)
