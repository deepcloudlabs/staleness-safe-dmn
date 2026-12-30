"""The chain  DMN file -> atoms -> outcome  against a second evaluator that knows nothing about atoms.

The second evaluator reads the cell texts itself and tests concrete numbers and strings.  It was written for this check
by the same authors, so it guards against slips in the code and not against a shared misreading of the standard.
  1. hand-written cases for hit policies, gaps, null, defaults, open and closed ends, invalid tables
  2. random tables written as DMN files and read back
  3. all readable tables of the corpus (needs the folder with the cloned repositories)
  4. the threshold tables of the replay, exported as DMN files (folder tables/) and read back
"""
import json
import random
import re
import sys
from fractions import Fraction as F
from pathlib import Path
from xml.sax.saxutils import escape, quoteattr

from lxml import etree

from core import NO_MATCH, Categorical, Numeric, atoms_of, compile_table
from dmn_read import VIOLATION, Unsupported, kids, local, read_table, tables_in, text

NS = "https://www.omg.org/spec/DMN/20191111/MODEL/"


# ---- second evaluator ----------------------------------------------------------------------------
def holds(cell, v):
    """Does the unary test (text) accept the value?"""
    cell = (cell or "").strip()
    if cell in ("", "-"):
        return True
    if cell.startswith("not") and cell[3:].lstrip().startswith("("):
        return not holds(cell[cell.index("(") + 1:cell.rindex(")")], v)
    return any(one(p.strip(), v) for p in re.findall(r'(?:"[^"]*"|[\[(\]][^"]*?\.\.[^"]*?[\])\[]|[^,"])+', cell) if p.strip())


def val(s):
    s = s.strip()
    return s[1:-1] if s[0] == '"' else {"true": True, "false": False}[s] if s in ("true", "false") else F(s)


def one(p, v):
    if ".." in p and p[0] != '"':
        lo, hi = p[1:-1].split("..")
        return (val(lo) <= v if p[0] == "[" else val(lo) < v) and (v <= val(hi) if p[-1] == "]" else v < val(hi))
    for op, f in (("<=", lambda a, b: a <= b), (">=", lambda a, b: a >= b), ("<", lambda a, b: a < b), (">", lambda a, b: a > b),
                  ("=", lambda a, b: a == b)):
        if p.startswith(op):
            return f(v, val(p[len(op):]))
    w = val(p)
    return type(w) is type(v) and w == v


def reference(dt, x):
    o = plain(dt, x)
    return NO_MATCH if o == ("null",) else o


def plain(dt, x):
    """Outcome of the table element for concrete values."""
    hit, agg = dt.get("hitPolicy", "UNIQUE").upper(), dt.get("aggregation")
    outs = [tuple(" ".join(text(o).split()) for o in kids(r, "outputEntry")) for r in kids(dt, "rule")
            if all(holds(text(c), v) for c, v in zip(kids(r, "inputEntry"), x))]
    if not outs:
        d = [kids(o, "defaultOutputEntry") for o in kids(dt, "output")]
        return tuple(text(e[0]) for e in d) if d and all(d) else NO_MATCH
    if hit == "UNIQUE":
        return outs[0] if len(outs) == 1 else VIOLATION
    if hit == "ANY":
        return outs[0] if len(set(outs)) == 1 else VIOLATION
    if hit == "FIRST":
        return outs[0]
    if hit == "COLLECT":
        if not agg:
            return ("bag", *sorted(outs))
        n = [F(o[0]) for o in outs] if agg != "COUNT" else outs
        return ("agg", {"SUM": sum, "MIN": min, "MAX": max, "COUNT": len}[agg](n))
    if hit == "RULE ORDER":
        return ("list", *outs)
    order = [[" ".join(p.split()) for p in re.findall(r'(?:"[^"]*"|[^,"])+', text(kids(o, "outputValues")[0]))] for o in kids(dt, "output")]
    rank = lambda o: [r.index(v) for r, v in zip(order, o)]
    return min(outs, key=rank) if hit == "PRIORITY" else ("list", *sorted(outs, key=rank))


def points(d, rng):
    """Concrete values: every cut, a value in every gap, values the table does not mention."""
    if isinstance(d, Numeric):
        c = d.cuts
        x = [c[0] - 1, *c, *((a + b) / 2 for a, b in zip(c, c[1:])), c[-1] + 1] if c else [F(0)]
    else:
        x = d.values + ([] if d.closed else ["<not mentioned>"])
    return [v for v in x if d.full >> d.atom(v) & 1]


def agree(dt, t, rng, limit=300):
    ax, n = [points(d, rng) for d in t.domains], 0
    for _ in range(limit):
        x = [rng.choice(a) for a in ax]
        assert t.eval(x) == reference(dt, x), (x, t.eval(x), reference(dt, x))
        n += 1
    return n


# ---- writing DMN files ----------------------------------------------------------------------------
def dmn(name, hit, inputs, outputs, rules, default=None, agg=None, note=""):
    """inputs: (expression, type); outputs: allowed values or None; rules: (cells, output)."""
    x = [f'<?xml version="1.0" encoding="UTF-8"?>', f"<!-- {escape(note)} -->" if note else "",
         f'<definitions xmlns="{NS}" id="d" name={quoteattr(name)} namespace="http://example.org/tables">',
         f' <decision id="t" name={quoteattr(name)}>', f'  <decisionTable hitPolicy="{hit}"' + (f' aggregation="{agg}"' if agg else "") + ">"]
    for k, (e, ty) in enumerate(inputs):
        x.append(f'   <input id="i{k}"><inputExpression typeRef="{ty}"><text>{escape(e)}</text></inputExpression></input>')
    x.append('   <output id="o">' + (f"<outputValues><text>{escape(outputs)}</text></outputValues>" if outputs else "") +
             (f"<defaultOutputEntry><text>{escape(default)}</text></defaultOutputEntry>" if default else "") + "</output>")
    for k, (cells, o) in enumerate(rules):
        x.append(f'   <rule id="r{k}">' + "".join(f"<inputEntry><text>{escape(c)}</text></inputEntry>" for c in cells) +
                 f"<outputEntry><text>{escape(o)}</text></outputEntry></rule>")
    return "\n".join(l for l in x + ["  </decisionTable>", " </decision>", "</definitions>", ""] if l)


def element(xml):
    return next(e for e in etree.fromstring(xml.encode()).iter() if local(e) == "decisionTable")


# ---- 1. hand-written cases ---------------------------------------------------------------------------
def cases():
    num = [("x", "number")]
    t = lambda *a, **k: element(dmn("case", *a, **k))
    row = []

    def check(name, dt, x, want):
        got = read_table(dt).eval(x)
        assert got == reference(dt, x) == want, (name, got, reference(dt, x), want)
        row.append(dict(case=name, input=[str(v) for v in x], outcome=str(want)))

    u = t("UNIQUE", num, None, [([">=1"], '"a"'), (["<=1"], '"b"')])
    check("overlapping Unique, point in the overlap", u, [F(1)], VIOLATION)
    check("overlapping Unique, point outside it", u, [F(2)], ('"a"',))
    a = t("ANY", num, None, [([">=1"], '"a"'), (["<=1"], '"b"')])
    check("Any with different outputs, in the overlap", a, [F(1)], VIOLATION)
    check("First, same rules", t("FIRST", num, None, [([">=1"], '"a"'), (["<=1"], '"b"')]), [F(1)], ('"a"',))
    p = t("PRIORITY", num, '"b", "a"', [([">=1"], '"a"'), (["<=1"], '"b"'), ([">0"], '"b"')])
    check("Priority, order b before a, b matched twice", p, [F(1)], ('"b"',))
    g = t("UNIQUE", num, None, [(["(1..2]"], '"a"')])
    check("no rule matches, no default", g, [F(1)], NO_MATCH)
    check("closed end", g, [F(2)], ('"a"',))
    check("open end", g, [F(1000001, 1000000)], ('"a"',))
    n = t("UNIQUE", num, None, [([">=1"], "null")])
    check("explicit null output, same as a missing rule", n, [F(1)], NO_MATCH)
    check("missing rule in the same table", n, [F(0)], NO_MATCH)
    d = t("UNIQUE", num, None, [([">=1"], '"a"')], default='"a"')
    check("default equal to a rule output", d, [F(0)], ('"a"',))
    e = t("UNIQUE", num, None, [([">=1"], "null")], default='"a"')
    check("default a, rule with output null matches", e, [F(1)], NO_MATCH)
    check("default a, no rule matches", e, [F(0)], ('"a"',))
    assert len(compile_table(read_table(e)).outcomes((read_table(e).domains[0].full,))) == 2
    assert len(compile_table(read_table(d)).outcomes((read_table(d).domains[0].full,))) == 1
    # the marker for null is no text: neither a string output nor an odd output text can be confused with it
    for text in ('"null"', '"<no rule>"', "<no rule>", '""'):
        s = t("UNIQUE", num, None, [([">=1"], text)])
        check(f"output text {text}", s, [F(1)], (text,))
        check(f"output text {text}, no rule matches", s, [F(0)], NO_MATCH)
        assert len(compile_table(read_table(s)).outcomes((read_table(s).domains[0].full,))) == 2
        assert json.loads(json.dumps(NO_MATCH)) == [None] != json.loads(json.dumps((text,)))
    check("negated list", t("UNIQUE", [("s", "string")], None, [(['not("a", "b,c")'], "1")]), ["b,c"], NO_MATCH)
    check("value not mentioned", t("UNIQUE", [("s", "string")], None, [(['not("a", "b,c")'], "1")]), ["z"], ("1",))
    check("Collect sum", t("COLLECT", num, None, [([">=1"], "2"), ([">=0"], "3")], agg="SUM"), [F(1)], ("agg", 5))
    for name, bad in (("expression in a cell", t("UNIQUE", num, None, [(["> y + 1"], "1")])),
                      ("Priority without an order", t("PRIORITY", num, None, [([">1"], "1")])),
                      ("Priority, output outside the order", t("PRIORITY", num, '"a"', [([">1"], '"c"')])),
                      ("text and number in one column", t("UNIQUE", num, None, [([">1"], "1"), (['"a"'], "2")]))):
        try:
            read_table(bad)
            raise AssertionError(name)
        except Unsupported as e:
            row.append(dict(case=name, input=[], outcome=f"file rejected: {e}"))
    # an output that is not constant is outside the model: the reader keeps the text, it does not evaluate it
    c = read_table(t("UNIQUE", num, None, [(["-"], "x")]))
    assert c.eval([F(1)]) == c.eval([F(2)])                       # same text, but the values 1 and 2: not in the main sample
    row.append(dict(case="output is the expression x", input=[], outcome=f"kept as text {c.eval([F(1)])}, not evaluated"))
    try:                                                        # empty box side
        compile_table(read_table(g)).is_safe((0,))
        raise AssertionError
    except ValueError as e:
        row.append(dict(case="empty box side", input=[], outcome="rejected"))
    return row


# ---- 2. random files -----------------------------------------------------------------------------------
def random_file(rng):
    kinds = [rng.choice("nnsb") for _ in range(rng.randint(1, 4))]

    def cell(k):
        if rng.random() < .25:
            return "-"
        if k == "b":
            return rng.choice(["true", "false"])
        if k == "s":
            s = ", ".join(f'"{v}"' for v in rng.sample(["a", "b", "c, d"], rng.randint(1, 2)))
            return f"not({s})" if rng.random() < .3 else s
        lo, hi = sorted(rng.sample(range(-5, 15), 2))
        s = rng.choice([f"<{lo}", f"<= {lo}.5", f">{hi}", f">={hi}", f"[{lo}..{hi}]", f"({lo}..{hi})", f"]{lo}..{hi}[", f"[{lo}..{hi})", f"{lo}, >{hi}"])
        return f"not({s})" if rng.random() < .15 else s
    hit = rng.choice(["UNIQUE", "ANY", "FIRST", "PRIORITY", "COLLECT", "RULE ORDER", "OUTPUT ORDER"])
    agg = rng.choice([None, "SUM", "MIN", "MAX", "COUNT"]) if hit == "COLLECT" else None
    vals = ["1", "2", "3"] if agg else ['"p"', '"q"', "null"]
    return dmn("random", hit, [(f"i{k}", dict(n="number", s="string", b="boolean")[c]) for k, c in enumerate(kinds)],
               ", ".join(vals) if hit in ("PRIORITY", "OUTPUT ORDER") else None,
               [([cell(k) for k in kinds], rng.choice(vals)) for _ in range(rng.randint(1, 6))],
               default=rng.choice([None, vals[0]]), agg=agg)


# ---- 4. the tables of the replay ------------------------------------------------------------------------
def export():
    from replay import AQ, AQ_NAMES, aqi, pca
    out = Path("tables")
    out.mkdir(exist_ok=True)
    done = {}
    for name, names, cuts, note in (
            ("pca_2008", ["RBCRWAJ", "IDT1RWAJR", "RBC1AAJ"], [(10, 6, 5), (8, 4, 4), (6, 3, 3)],
             "12 CFR 325.103 before 2015. Ratios in percent: total risk-based, tier 1 risk-based, leverage. Simplified: no "
             "supervisory orders, no exception for highly rated banks, no critically undercapitalized category."),
            ("pca_2024", ["RBCRWAJ", "IDT1RWAJR", "RBCT1CER", "RBC1AAJ"], [(10, 8, 6.5, 5), (8, 6, 4.5, 4), (6, 4, 3, 3)],
             "12 CFR 324.403. Ratios in percent: total, tier 1, common equity tier 1, leverage. Same simplifications.")):
        n = len(names)
        rules = [([f">={F(str(c))}" if F(str(c)).denominator == 1 else f">={c}" for c in cuts[0]], '"well"'),
                 ([f">={c}" for c in cuts[1]], '"adequate"')]
        rules += [(["-"] * k + [f"<{cuts[2][k]}"] + ["-"] * (n - 1 - k), '"significantly under"') for k in range(n)]
        rules.append((["-"] * n, '"under"'))
        done[name] = (dmn(name, "FIRST", [(x, "number") for x in names], None, rules, note=note), pca(cuts))
    names = list(AQ)
    rules = [(["-"] * i + [f">={c}"] + ["-"] * (len(names) - 1 - i), f'"{AQ_NAMES[j + 1]}"') for i, p in enumerate(names) for j, c in enumerate(AQ[p])]
    rules.append((["-"] * len(names), '"Good"'))
    note = ("Simplified table after 40 CFR Part 58, Appendix G, Table 2. Units and averages: PM2.5 ug/m3 24 h, PM10 ug/m3 24 h, O3 ppm 8 h, "
            "CO ppm 8 h, SO2 ppb 1 h, NO2 ppb 1 h. Left out: 1 h ozone, 24 h SO2 and the breakpoints that need them.")
    done["aqi_2024"] = (dmn("aqi_2024", "PRIORITY", [(p, "number") for p in names], ", ".join(f'"{a}"' for a in AQ_NAMES[::-1]), rules, note=note), aqi())
    rng, n = random.Random(3), 0
    for name, (xml, t) in done.items():
        (out / f"{name}.dmn").write_text(xml, encoding="utf8")
        (_, back, why), = tables_in(out / f"{name}.dmn")
        assert back is not None, why
        dt = element(xml)
        ax = [points(d, rng) for d in back.domains]
        for _ in range(20000):
            x = [rng.choice(a) for a in ax]
            o = t.eval([float(v) for v in x])
            assert back.eval(x) == (f'"{o}"',) == reference(dt, x)
            n += 1
    return dict(files=len(done), points=n)


if __name__ == "__main__":
    out = dict(cases=cases())
    for r in out["cases"]:
        print(f"  {r['case']:46} {', '.join(r['input']):18} -> {r['outcome']}")
    rng, n, files = random.Random(6), 0, 0
    while files < 5000:
        xml = random_file(rng)
        dt = element(xml)
        n += agree(dt, read_table(dt), rng, 40)
        files += 1
    out["random"] = dict(files=files, points=n)
    print("random files", files, "points", n, "differences 0")
    out["replay_tables"] = export()
    print("replay tables", out["replay_tables"])
    if len(sys.argv) > 1:
        tables = n = 0
        for f in sorted(Path(sys.argv[1]).rglob("*.dmn")):
            try:
                root = etree.parse(str(f), etree.XMLParser(resolve_entities=False, no_network=True, huge_tree=True)).getroot()
            except (OSError, etree.XMLSyntaxError):
                continue
            for dt in root.iter():
                if local(dt) == "decisionTable":
                    try:
                        t = read_table(dt)
                    except Unsupported:
                        continue
                    tables += 1
                    n += agree(dt, t, rng, 60)
        out["corpus"] = dict(tables=tables, points=n)
        print("corpus tables", tables, "points", n, "differences 0")
    json.dump(out, open("results/test_semantics.json", "w"), indent=1)
