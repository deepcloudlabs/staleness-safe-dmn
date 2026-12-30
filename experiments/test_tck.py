"""Our reader against the expected results of the DMN Technology Compatibility Kit (TCK), which others wrote.

usage: python test_tck.py <folder of the cloned repository dmn-tck/tck>
For every result node of every test case whose decision is a decision table, or a call of a business knowledge model
that is a decision table, the table is read by dmn_read.py and evaluated on the inputs of the test case.  An intermediate
decision is computed the same way.  If it needs FEEL that our reader does not support, its expected value in the test case
is used as the input of the table.  Nothing is dropped silently: every skipped node is counted with its reason.
Conventions of the comparison: a violated hit policy, no matching rule and an error are null; Collect is a multiset.
The second evaluator of test_semantics.py is checked on the same nodes.
"""
import json
import re
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from lxml import etree

from core import NO_MATCH
from dmn_read import VIOLATION, Unsupported, constant, kids, literal, local, read_table, text
from test_semantics import plain

NIL = "{http://www.w3.org/2001/XMLSchema-instance}nil"
TYPE = "{http://www.w3.org/2001/XMLSchema-instance}type"
norm = lambda s: " ".join((s or "").split())


class Skip(Exception):
    pass


def parse(f):
    return etree.parse(str(f), etree.XMLParser(resolve_entities=False, no_network=True)).getroot()


def given(e):
    """Value of an inputNode, an expected element, a list item or a component."""
    for c in e:
        if local(c) == "value":
            if c.get(NIL) == "true":
                return None
            ty, v = (c.get(TYPE) or "string").split(":")[-1], c.text or ""
            return v if ty == "string" else v.strip() == "true" if ty == "boolean" else \
                F(v.strip()) if ty in ("decimal", "double", "integer", "float") else (ty, v)
        if local(c) == "list":
            return None if c.get(NIL) == "true" else [given(i) for i in kids(c, "item")]
    comp = kids(e, "component")
    return {norm(c.get("name")): given(c) for c in comp} if comp else None


def lookup(path, scope):
    """A name or a path a.b.c; names may contain blanks."""
    path = norm(path)
    try:
        return literal(path)
    except Unsupported:
        pass
    if path in scope:
        return scope[path]()
    for k in sorted(scope, key=len, reverse=True):
        if path.startswith(k + "."):
            v = scope[k]()
            for p in path[len(k) + 1:].split("."):
                if not isinstance(v, dict) or norm(p) not in v:
                    raise Skip("input expression outside the reader")
                v = v[norm(p)]
            return v
    raise Skip("input expression outside the reader")


class Model:
    def __init__(self, root):
        self.dec = {norm(d.get("name")): d for d in kids(root, "decision")}
        self.bkm = {norm(d.get("name")): d for d in kids(root, "businessKnowledgeModel")}
        self.cache, self.hits = {}, {}

    def table(self, dt):
        if dt not in self.cache:
            try:
                t = read_table(dt)
                ok = all(constant(r.output) for r in t.rules) and (t.default == NO_MATCH or constant(t.default))
                self.cache[dt] = t if ok or t.hit == "CCOUNT" else "computed output"
            except Unsupported as e:
                self.cache[dt] = str(e)
        if isinstance(self.cache[dt], str):
            raise Skip(self.cache[dt])
        return self.cache[dt]

    def logic(self, name):
        """-> (table element, bindings or None) or None"""
        d = self.dec.get(name)
        for c in d if d is not None else ():
            if local(c) == "decisionTable":
                return c, None
            if local(c) == "invocation":
                b = self.bkm.get(norm(text(kids(c, "literalExpression")[0])))
                dts = [x for e in kids(b, "encapsulatedLogic") for x in kids(e, "decisionTable")] if b is not None else []
                if dts:
                    return dts[0], {norm(kids(x, "parameter")[0].get("name")): text(kids(x, "literalExpression")[0]) for x in kids(c, "binding")}
        return None

    def run(self, name, case, used):
        """Outcome of a decision by our reader and by the second evaluator."""
        dt, bind = self.logic(name)
        t = self.table(dt)
        scope = {n: (lambda v=v: v) for n, v in case["in"].items()}
        scope |= {n: (lambda n=n: self.inner(n, case, used)) for n in self.dec if n != name}
        if bind is not None:
            outer = scope
            scope = {p: (lambda e=e: lookup(e, outer)) for p, e in bind.items()}
        x = [lookup(text(kids(i, "inputExpression")[0]), scope) for i in kids(dt, "input")]
        if any(v is None for v in x):
            raise Skip("null input")
        if any(isinstance(v, (list, dict, tuple)) for v in x):
            raise Skip("input is not a number, string or boolean")
        for d, v in zip(t.domains, x):
            if not d.full >> d.atom(v) & 1:
                raise Skip("input outside the allowed values")
        self.hits.setdefault(dt, set()).update(
            j for j, r in enumerate(t.rules) if all(m >> d.atom(v) & 1 for m, d, v in zip(r.tests, t.domains, x)))
        names = [norm(o.get("name")) for o in kids(dt, "output")]
        return [plainer(o, names, t.hit) for o in (t.eval(x), plain(dt, x))]

    def inner(self, name, case, used):
        if self.logic(name):
            try:
                return self.run(name, case, used)[0]
            except Skip:
                pass
        if name in case["out"]:
            used.add(name)
            return case["out"][name]
        raise Skip("intermediate decision outside the reader")


def plainer(o, names, hit):
    """Our outcome in the form of the test cases."""
    if o in (NO_MATCH, VIOLATION):
        return None
    if o[0] == "agg":
        return F(o[1])

    def one(r):
        v = [None if s in ("null", "", "-") else literal(s) for s in r]
        return v[0] if len(v) == 1 else dict(zip(names, v))
    if o[0] in ("bag", "list") and hit in "CRO":
        v = [one(r) for r in o[1:]]
        return sorted(v, key=repr) if hit == "C" else v
    return one(o)


def check(folder):
    res, skipped, bad, total, files = Counter(), Counter(), [], 0, set()
    rows, rules, seen = [], [0, 0], set()
    root = Path(folder) / "TestCases"
    for f in sorted(root.rglob("*-test-*.xml")):
        r = parse(f)
        m = f.parent / norm(kids(r, "modelName")[0].text)
        model = Model(parse(m))
        for tc in kids(r, "testCase"):
            res_nodes = [n for n in kids(tc, "resultNode")]
            case = {"in": {norm(n.get("name")): given(n) for n in kids(tc, "inputNode")},
                    "out": {norm(n.get("name")): given(kids(n, "expected")[0]) for n in res_nodes if kids(n, "expected")}}
            for n in res_nodes:
                total += 1
                name = norm(n.get("name"))
                if n.get("type", "decision") != "decision" or name not in model.dec or not model.logic(name):
                    skipped["(not a decision table)"] += 1
                    continue
                want, used = case["out"].get(name), set()
                try:
                    a, b = model.run(name, case, used)
                except Skip as e:
                    skipped[str(e)] += 1
                    rows.append((f.parent.name, tc.get("id"), name, f"skipped: {e}"))
                    continue
                t = model.table(model.logic(name)[0])
                if t.hit == "C" and isinstance(want, list):
                    want = sorted(want, key=repr)
                ok = a == want and b == want
                res["agree" if ok else "differ", t.hit] += 1
                res["expected value of an intermediate decision used"] += bool(used)
                res["outcome null"] += want is None
                files.add(f.parent.name)
                rows.append((f.parent.name, tc.get("id"), name, "agrees" if ok else "DIFFERS"))
                if not ok:
                    bad.append((f.parent.name, tc.get("id"), name, a, b, want))
        for dt, h in model.hits.items():
            key = (str(m), dt.sourceline)
            if key not in seen:
                seen.add(key)
                rules[0] += len(h)
                rules[1] += len(model.table(dt).rules)
    out = dict(result_nodes=total, checked=sum(v for k, v in res.items() if k[0] in ("agree", "differ")), differences=len(bad),
               test_folders=len(files), tables=len(seen), rules_that_matched=rules[0], rules=rules[1],
               by_hit_policy={k[1]: v for k, v in sorted(res.items(), key=str) if k[0] == "agree"},
               intermediate_taken_from_test=res["expected value of an intermediate decision used"], expected_null=res["outcome null"],
               skipped=dict(skipped.most_common()))
    return out, bad, rows


def lending(folder):
    """The rewritten lending graph and our hand transcription of the model against the expected results of the two
    lending models in the TCK (0004: the tables of data/lending1.dmn; 0087: chapter 11 of the standard)."""
    import test_lending as hand
    from lending import load, value
    graphs = {k.split()[0]: v[0] for k, v in load("data/lending1.dmn").items()}
    key = lambda s: re.sub(r"[^a-z]", "", s.lower()).replace("martital", "marital")
    flat = lambda d: {a: b for k, v in d.items() for a, b in (flat(v).items() if isinstance(v, dict) else [(key(k), v)])}
    final = middle = 0
    for d in ("0004-lending", "0087-chapter-11-example"):
        for tc in kids(parse(Path(folder) / f"TestCases/compliance-level-3/{d}/{d}-test-01.xml"), "testCase"):
            i = flat({n.get("name"): given(n) for n in kids(tc, "inputNode")})
            r = i["rate"] / 12
            pay = i["amount"] * r / (1 - 1 / (1 + r) ** int(i["term"])) + {"STANDARD LOAN": 20, "SPECIAL LOAN": 25}[i["producttype"]]
            D = hand.D
            x = dict(age=i["age"], marital=i["maritalstatus"], job=i["employmentstatus"], existing=i["existingcustomer"],
                     credit=i["creditscore"], bankrupt=i["bankrupt"], instalment=D(pay.numerator) / D(pay.denominator),
                     **{k: D(int(i[k])) for k in ("income", "expenses", "repayments")})
            free = i["income"] - i["expenses"] - i["repayments"]
            vec = [x["age"], x["marital"], x["job"], x["existing"], pay / free if free > 0 else F(10 ** 9), x["credit"], x["bankrupt"]]
            s = hand.risk_score(x["age"], x["marital"], x["job"])
            pre, post = hand.pre_risk(x["existing"], s), hand.post_risk(x["existing"], s, x["credit"])
            aff = lambda risk: hand.affordable(x["income"], x["expenses"], x["repayments"], risk, x["instalment"])
            ours = dict(applicationriskscore=s, prebureauriskcategory=pre, postbureauriskcategory=post,
                        prebureauaffordability=aff(pre), postbureauaffordability=aff(post))
            for n in kids(tc, "resultNode"):
                want, name = given(kids(n, "expected")[0]), n.get("name")
                if name in graphs:
                    g = graphs[name]
                    a = value(g.run([d.atom(v) for d, v in zip(g.domains, vec)])[-1])
                    b = hand.strategy(x) if name == "Strategy" else hand.routing(x)
                    assert a == b == want, (d, tc.get("id"), name, a, b, want)
                    final += 1
                elif key(name) == "requiredmonthlyinstallment":
                    assert abs(float(pay) - float(want)) < 1e-6
                    middle += 1
                elif key(name) in ours:
                    assert ours[key(name)] == want, (d, tc.get("id"), name, ours[key(name)], want)
                    middle += 1
    return dict(final_decisions=final, intermediate_values=middle, differences=0)


def controls(folder):
    """Can this test fail?  Deliberate mistakes in the reader and the number of result nodes that reveal them."""
    import dmn_read as R
    good_parse, good_out, res = R.parse_test, R.DmnTable._outcome, {}

    def tests(change):
        def f(s):
            neg, ts = good_parse(s)
            return neg, [change(t) if t[0] == "iv" else t for t in ts]
        return f
    inf = float("inf")
    ends = {"lower end closed instead of open and vice versa": lambda t: (*t[:3], not t[3] if t[1] != -inf else t[3], t[4]),
            "upper end closed instead of open and vice versa": lambda t: (*t[:4], not t[4] if t[2] != inf else t[4])}
    for name, ch in ends.items():
        R.parse_test = tests(ch)
        res[name] = check(folder)[0]["differences"]
    R.parse_test = good_parse

    def swap(a, b):
        def f(self, m):
            h, self.hit = self.hit, b if self.hit == a else self.hit
            try:
                return good_out(self, m)
            finally:
                self.hit = h
        return f

    def last(self, m):
        return self.rules[m[-1]].output if self.hit == "F" and m else good_out(self, m)

    def worst(self, m):
        return max((self.rules[j].output for j in m), key=self.rank.get) if self.hit == "P" and m else good_out(self, m)
    for name, f in {"First takes the last rule": last, "Priority takes the lowest output": worst, "Output order read as rule order": swap("O", "R"),
                    "Any read as Unique": swap("A", "U"), "sum read as maximum": swap("CSUM", "CMAX"), "minimum read as maximum": swap("CMIN", "CMAX")}.items():
        R.DmnTable._outcome = f
        res[name] = check(folder)[0]["differences"]
    R.DmnTable._outcome = good_out
    return res


def main(folder):
    out, bad, rows = check(folder)
    out["lending"] = lending(folder)
    out["deliberate_mistakes"] = controls(folder)
    print(json.dumps(out, indent=1))
    for b in bad:
        print("DIFFERS", b)
    out["rows"] = rows
    json.dump(out, open("results/test_tck.json", "w"), indent=1)
    return bad


if __name__ == "__main__":
    sys.exit(bool(main(sys.argv[1])))
