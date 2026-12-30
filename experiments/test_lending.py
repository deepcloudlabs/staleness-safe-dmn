"""The rewritten lending graph against a direct transcription of the source model, on raw inputs.

usage: python test_lending.py [data/lending1.dmn]
The functions below follow the FEEL text of the file by hand and use none of our classes: income, expenses, repayments
and instalment are separate numbers, the sum of the score is a sum, null is None.  Instalment > 0 is assumed.
"""
import json
import random
import sys
from collections import Counter
from decimal import Decimal as D
from fractions import Fraction as Fr

from core import NO_MATCH
from lending import load, value


def risk_score(age, marital, job):
    s = 32 if 18 <= age <= 21 else 35 if 22 <= age <= 25 else 40 if 26 <= age <= 35 else 43 if 36 <= age <= 49 else 48
    return s + {"S": 25, "M": 45}[marital] + {"UNEMPLOYED": 15, "EMPLOYED": 45, "SELF-EMPLOYED": 36, "STUDENT": 18}[job]


def pre_risk(existing, s):
    if existing:
        return "DECLINE" if s < 80 else "HIGH" if s < 90 else "MEDIUM" if s <= 110 else "LOW"
    return "HIGH" if s < 100 else "MEDIUM" if s < 120 else "LOW" if s < 130 else "VERY LOW" if s > 130 else None


def post_risk(existing, s, c):
    if existing:
        lo, hi = (580, 600) if s <= 100 else (590, 615)
    elif s > 130:
        return "VERY LOW"
    else:
        lo, hi = (590, 610) if s < 120 else (600, 625)
    return "HIGH" if c < lo else "MEDIUM" if c <= hi else "LOW"


def affordable(income, expenses, repayments, risk, instalment):
    k = {"HIGH": D("0.6"), "DECLINE": D("0.6"), "MEDIUM": D("0.7"), "LOW": D("0.8"), "VERY LOW": D("0.8")}.get(risk)
    return False if k is None else (income - (expenses + repayments)) * k > instalment      # null > x is null: else branch


def strategy(x):
    r = pre_risk(x["existing"], risk_score(x["age"], x["marital"], x["job"]))
    a = affordable(x["income"], x["expenses"], x["repayments"], r, x["instalment"])
    if r == "DECLINE" or not a or x["age"] < 18:
        return "DECLINE"
    return {"HIGH": "BUREAU", "MEDIUM": "BUREAU", "LOW": "BUREAU", "VERY LOW": "THROUGH"}[r]


def routing(x):
    r = post_risk(x["existing"], risk_score(x["age"], x["marital"], x["job"]), x["credit"])
    if not affordable(x["income"], x["expenses"], x["repayments"], r, x["instalment"]) or x["bankrupt"]:
        return "DECLINE"
    return "REFER" if r == "HIGH" or x["credit"] < 580 else "ACCEPT"


def main(path="data/lending1.dmn", n=60000):
    graphs = {k.split()[0]: v[0] for k, v in load(path).items()}
    rng = random.Random(12)
    seen, special = Counter(), Counter()
    for _ in range(n):
        x = dict(age=rng.choice([18, 21, 22, 25, 26, 35, 36, 49, 50, 120, rng.randint(18, 120)]), marital=rng.choice("SM"),
                 job=rng.choice(["UNEMPLOYED", "EMPLOYED", "SELF-EMPLOYED", "STUDENT"]), existing=rng.random() < .5,
                 credit=rng.choice([579, 580, 581, 589, 590, 599, 600, 601, 610, 611, 615, 616, 625, 626, rng.randint(300, 850)]),
                 bankrupt=rng.random() < .3, expenses=D(rng.randint(0, 3000)), repayments=D(rng.randint(0, 2000)))
        x["instalment"] = D(rng.randint(1, 200000)) / 100
        kind = rng.random()
        if kind < .3:                              # exactly on a threshold, if the quotient is a finite decimal
            k = rng.choice([6, 7, 8])
            x["instalment"] = D(rng.randint(1, 300) * k)
            free = x["instalment"] * 10 / k
            special["exact threshold"] += 1
        else:
            free = D(rng.randint(-1500, 6000)) if kind < .9 else D(0)
            special["disposable income <= 0"] += free <= 0
        x["income"] = free + x["expenses"] + x["repayments"]
        burden = Fr(x["instalment"]) / Fr(free) if free > 0 else Fr(10 ** 9)      # stands for "infinite"
        vec = [x["age"], x["marital"], x["job"], x["existing"], burden, x["credit"], x["bankrupt"]]
        for name, ref in (("Strategy", strategy), ("Routing", routing)):
            g = graphs[name]
            got = value(g.run([d.atom(v) for d, v in zip(g.domains, vec)])[-1])
            assert got == ref(x), (name, x, got, ref(x))
            seen[name, got] += 1
        special["risk score 130, new customer"] += not x["existing"] and risk_score(x["age"], x["marital"], x["job"]) == 130
    out = dict(points=n, differences=0, special=dict(special), outcomes={" ".join(k): v for k, v in seen.items()})
    print(out)
    json.dump(out, open("results/test_lending.json", "w"), indent=1)


if __name__ == "__main__":
    main(*sys.argv[1:])
