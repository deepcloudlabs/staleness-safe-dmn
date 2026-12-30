"""Builds the figure of the paper and the tables of the supplement from results/*.json and prints the numbers used in
the text."""
import json
import statistics as st
from pathlib import Path

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt

SRC = Path(__file__).resolve().parent.parent / "src"
INK, SOFT, GRID = "#191919", "#666666", "#dddddd"
COL = {"ttl": "#257de0", "tuned": "#f47230", "once": "#00b894", "column": "#8e5bd0"}
NAME = {"ttl": "one TTL", "tuned": "tuned TTL per input", "once": "pull, Ess(B)", "column": "column thresholds"}
MARK = {"ttl": "o", "tuned": "s", "once": "D", "column": "^"}


def load(case, rule=""):
    r = json.load(open(f"results/replay_{case}.json"))
    p = Path(f"results/tuned_{case}{rule}.json")
    return r, (json.load(open(p)) if p.exists() else [])


def at_reads(rows, x):
    """Error at x reads per decision; mixing two neighbouring settings gives the straight line between them."""
    pts = sorted((q["reads_per_decision"], q["error"]) for q in rows)
    for (a, ea), (b, eb) in zip(pts, pts[1:]):
        if a <= x <= b:
            return ea + (eb - ea) * (x - a) / (b - a)


def reads_for(rows, err):
    pts = sorted((q["error"], q["reads_per_decision"]) for q in rows)
    for (a, ra), (b, rb) in zip(pts, pts[1:]):
        if a <= err <= b:
            return ra + (rb - ra) * (err - a) / (b - a)


plt.rcParams.update({"font.family": "serif", "font.size": 8, "pdf.fonttype": 42, "axes.edgecolor": SOFT,
                     "axes.linewidth": 0.6, "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK})
fig, axes = plt.subplots(1, 2, figsize=(4.8, 1.95), layout="constrained")
for ax, case, title in zip(axes, ("fdic08", "beijing"), ("Bank capital (3 inputs)", "Air quality (6 inputs)")):
    r, tuned = load(case)
    series = {"column": [q for q in r["rows"] if q["policy"] == "column"],      # drawn first, with larger marks: Ess(B) lies on top
              "ttl": [q for q in r["rows"] if q["policy"] == "ttl"], "tuned": tuned,
              "once": [q for q in r["rows"] if q["policy"] == "once"]}
    for k, rows in series.items():
        pts = sorted((q["reads_per_decision"], 100 * q["error"]) for q in rows if q["error"] > 0)
        ax.plot(*zip(*pts), color=COL[k], lw=2.6 if k == "column" else 1.4, marker=MARK[k], ms=6 if k == "column" else 3.4, mec="white", mew=0.5, label=NAME[k])
    ax.set_yscale("log")
    ax.set_title(title, fontsize=8, loc="left")
    ax.set_xlabel("input reads per decision")
    ax.grid(axis="y", color=GRID, lw=0.5)
    ax.set_axisbelow(True)
    ax.spines[["top", "right"]].set_visible(False)
    ax.yaxis.set_major_formatter(lambda v, _: f"{v:g}")
    ax.set_xlim(0)
axes[0].set_ylabel("wrong decisions (%)")
h, l = axes[1].get_legend_handles_labels()
fig.legend(h, l, loc="outside upper center", ncol=4, frameon=False, fontsize=7.5, handlelength=1.6, columnspacing=1.0)
fig.savefig(SRC / "fig_tradeoff.pdf", metadata={"Creator": None, "Producer": None, "CreationDate": None})

for case in ("fdic08", "beijing", "fdic24"):
    r, tuned = load(case)
    ttl = [q for q in r["rows"] if q["policy"] == "ttl"]
    print(case, "decisions", r["rows"][0]["decisions"], "changes", r["step_changes"], "/", r["step_pairs"], "regions", r["regions"])
    for m in ("once", "adaptive", "all"):
        for q in r["rows"]:
            if q["policy"] == m and q["parameter"] in (0.05, 0.02, 0.01, 0.002):
                x = q["reads_per_decision"]
                f = lambda v: "-" if v is None else f"{100 * v:.3f}%"
                print(f"  {m:8} a={q['parameter']:<6} reads {x:.3f} error {100 * q['error']:.3f}%  ttl {f(at_reads(ttl, x))}"
                      f"  tuned {f(at_reads(tuned, x)) if tuned else '-'}  tuned reads for same error "
                      f"{reads_for(tuned, q['error']) if tuned else None}")

def tex(rows, tuned, name, independent=()):
    """All settings, also those with zero wrong decisions, which the logarithmic figure cannot show."""
    label = {"ttl": "One TTL", "never": "Never refresh", "events": "Event-driven", "push": "Push with zones", "all": "Pull, all inputs",
             "once": r"Pull, $\Ess(B)$", "adaptive": "Pull, one by one", "single": "Inputs judged alone", "column": "Column thresholds",
             "distance": "Distance rule"}
    out = []
    for q in rows:
        if q["policy"] == "narrow":
            continue
        p = "--" if q["parameter"] is None else f"{q['parameter']:g}"
        lo, hi = q["error_ci"]
        calls = "--" if q["policy"] in ("events", "push") else f"{q['calls'] / q['decisions']:.3f}"
        rounds = "--" if q["policy"] in ("events", "push") else f"{q['rounds'] / q['decisions']:.3f}"
        out.append(f"{label[q['policy']]} & {p} & {q['reads_per_decision']:.4f} & {calls} & {rounds} & {q['wrong']} & {100 * q['error']:.4f} [{100 * lo:.3f}, {100 * hi:.3f}] & {q['optimistic']}\\\\")
    for label2, group in (("Tuned TTL, common phase", tuned), ("Tuned TTL, independent", independent)):
        for q in group:
            lo, hi = q["error_ci"]
            out.append(f"{label2} & {','.join(map(str, q['parameter']))} & {q['reads_per_decision']:.4f} & {q['calls'] / q['decisions']:.3f} & {q['rounds'] / q['decisions']:.3f} & "
                       f"{q['wrong']} & {100 * q['error']:.4f} [{100 * lo:.3f}, {100 * hi:.3f}] & {q['optimistic']}\\\\")
    (SRC / f"tab_all_{name}.tex").write_text("\n".join(out) + "\n", encoding="utf8")


for case in ("fdic08", "beijing", "fdic24"):
    r, tuned = load(case)
    tex(r["rows"], tuned, case, load(case, "_independent")[1])
    for q in r["rows"]:
        if q["parameter"] in (0.02, 0) and q["policy"] != "narrow":
            print(case, q["policy"], q["parameter"], "reads %.2f calls %.2f error %.3f [%.3f, %.3f]" % (q["reads_per_decision"], q["calls"] / q["decisions"], 100 * q["error"], *(100 * x for x in q["error_ci"])))
import corpus
corpus.summarise(json.load(open("results/corpus.json"))["rows"])

# ------------------------------------------------------------------ further tables of the supplement
name = {"fdic08": "Banks", "beijing": "Air quality"}
env, cmp, pha = [], [], []
for case in ("fdic08", "beijing"):
    for q in json.load(open(f"results/compare_{case}.json"))["rows"]:
        kind, a = q["policy"].split("|")
        if kind != "once":
            continue
        c = q["counts"]
        pct = lambda x, y: f"{100 * x / y:.3f}" if y else "--"
        env.append(f"{name[case]} & {a} & {c['stale']} & {pct(c['left_envelope'], c['stale'])} & {pct(c['left_box'], c['stale'])} & {pct(c['any_left'], c['decisions'])}"
                   f" & {c['reused']} & {pct(c['reused_any_env'], c['reused'])} & {pct(c['reused_env'], c['reused'])} & {pct(c['reused_any_left'], c['reused'])} & {pct(c['reused_left'], c['reused'])} & {c['wrong_reused']} & {c['wrong'] - c['wrong_reused']}"
                   f" & {c['read_outside']} & {c['reopened']} & {c['extra_reads']}\\\\")
        if q.get("neighbours"):
            v = lambda x: x["vector"].strip("()").replace(" ", "") + f": {x['reads']:.4f}, {100 * x['error']:.4f}"
            num = lambda x: r"$\infty$" if x > 1e6 else f"{x:.1f}"
            e, m = q["entities"], q.get("months") or {}
            ci = lambda z, f: f"[{f(z[0])}, {f(z[1])}]"
            pp = lambda x: f"{100 * x:.2f}"
            cmp.append(f"{name[case]} & {a} & {q['reads']:.4f} & {100 * q['error']:.4f} & {v(q['neighbours'][0])} & {v(q['neighbours'][1])} & {q['share_of_dearer']:.3f} & {100 * q['tuned']:.3f} & "
                       f"{'--' if not q['error'] else num(q['tuned'] / q['error'])} & {ci(e['ratio'], num) if q['error'] else '--'} & {ci(e['difference'], pp)} & {ci(m['ratio'], num) if m else '--'} & {e['zero_errors']}\\\\")
            f = q["phases"]
            span = lambda z: f"{100 * min(z):.3f}--{100 * max(z):.3f}" if all(w is not None and w == w for w in z) else "--"
            r1, r2 = (("--", "--") if not q["error"] else (num(q["tuned"] / q["error"]), num(f["independent"] / q["error"])))
            pha.append(f"{name[case]} & {a} & {100 * q['one_ttl']:.3f} & {100 * q['tuned']:.3f} & {span(f['other_seeds']['common'])} & {r1} & {100 * f['independent']:.3f} & "
                       f"{span(f['other_seeds']['independent'])} & {r2} & {ci(f['independent_ratio'], num) if q['error'] and f['independent_ratio'] else '--'}\\\\")
(SRC / "tab_phases.tex").write_text("\n".join(pha) + "\n", encoding="utf8")
(SRC / "tab_envelopes.tex").write_text("\n".join(env) + "\n", encoding="utf8")
(SRC / "tab_paired.tex").write_text("\n".join(cmp) + "\n", encoding="utf8")
fix = []
for key, q in json.load(open("results/prospective.json")).items():
    if "fixed" not in q:
        continue
    f, h, (case, a) = q["fixed"], q.get("hindsight"), key.split()
    vec = lambda v: ",".join(map(str, v))
    fix.append(f"{name[case]} & {a} & {q['learning_reads']:.3f} & {q['pull']['reads']:.3f} & {100 * q['pull']['error']:.3f} & {vec(f['pair'][0])} & {vec(f['pair'][1])} & {f['share']:.3f} & {f['reads']:.3f} & "
               f"{100 * f['error']:.3f} & {num(f['ratio']) if f['ratio'] else '--'} & {ci(f['interval'], num) if f['ratio'] else '--'} & {'%.3f' % (100 * h['error']) if h else '--'} & {num(h['ratio']) if h and h['ratio'] else '--'}\\\\")
(SRC / "tab_fixed.tex").write_text("\n".join(fix) + "\n", encoding="utf8")
time_rows = []
order = ["full", "gaps", "almost", "overlap"]
for x in sorted(json.load(open("results/scale.json"))["rows"], key=lambda x: (order.index(x["kind"]), x["inputs"], x["rules"])):
    def cell(k):
        return " & ".join(f"{x[k][s]:.2f}" for s in ("median", "p95", "max")) if k in x else "-- & -- & --"
    h = "narrow_direct" if x["kind"] != "overlap" else "narrow_diagram"
    met = lambda k: f"{x[k]:.1f}" if k in x else "--"
    build = r"$>$20\,s" if "diagram" in x else f"{x['diagram_ms'] / 1000:.2f}\\,s"
    nodes = x["diagram"].split("with ")[1].split()[0] + "+" if "diagram" in x else x["nodes"]
    time_rows.append(f"{x['kind']} & {x['inputs']} & {x['rules']} & {cell(h)} & {cell(h.replace('narrow', 'wide'))} & {met('narrow_rules_met')} & {met('wide_rules_met')} & "
                     f"{'%.2f' % x['narrow_empty_at_first_input'] if 'narrow_empty_at_first_input' in x else '--'} & {build} & {nodes} & {x.get('boxes_in_list', '--')} & {('%.1f' % x['peak_mb']) if 'peak_mb' in x else '--'}\\\\")
(SRC / "tab_time.tex").write_text("\n".join(time_rows) + "\n", encoding="utf8")
