"""Paired comparison of the policies from the counters stored by replay.py and tuned_ttl.py.

For every setting of our method: the error of tuned TTLs at the same average number of reads.  The two tuned
settings next to it are mixed (a share p of the banks or stations uses one, the rest the other), which gives the
straight line between them on average.  Bootstrap: the same entities (or months) are drawn for both methods and the
interpolation is repeated in every draw.  The same is done for tuned TTLs whose inputs have independent phases, and the
error of the tuned TTLs is computed again for nine other draws of the phases.  Output: results/compare_<case>.json"""
import json
import sys

import numpy as np

from replay import FIELDS

K = {f: k for k, f in enumerate(FIELDS)}
BOOTS = 2000


def line(x, reads, err):
    """Error at x reads on the piecewise linear curve; nan outside its range."""
    o = np.argsort(reads)
    return float(np.interp(x, reads[o], err[o], left=np.nan, right=np.nan))


def main(names):
    for name in names:
        rep, tun = (dict(np.load(f"results/{f}_{name}.npz", allow_pickle=False)) for f in ("raw", "raw_tuned"))
        ents = rep["entities"]
        tv = list(tun)
        T = np.stack([tun[v][..., :6] for v in tv]).astype(float)           # setting x entity x block x counter
        ind = dict(np.load(f"results/raw_tuned_{name}_independent.npz", allow_pickle=False))
        T2 = np.stack([v[..., :6] for v in ind.values()]).astype(float)
        seeds = {q: json.load(open(f"results/tuned_{name}{s}.json")) for q, s in (("common", ""), ("independent", "_independent"))}
        rng = np.random.default_rng(12)
        ne, nb = T.shape[1:3]
        base = [k for k in rep if k.startswith("ttl|")]
        O = np.stack([rep[k][..., :6] for k in base]).astype(float)
        out = []

        def curve(X):                                                        # setting x counter -> reads, error
            return X[:, 2] / X[:, 0], X[:, 1] / X[:, 0]

        draws = dict(entities=rng.integers(0, ne, (BOOTS, ne)))
        if name == "beijing":
            draws["months"] = rng.integers(0, nb, (BOOTS, nb))
        for k in rep:
            if k.split("|")[0] not in ("once", "adaptive", "all", "column", "single", "distance"):
                continue
            A = rep[k].astype(float)
            t = A.sum((0, 1))
            d = t[0]
            x, e = t[2] / d, t[1] / d
            tr, te = curve(T.sum((1, 2)))
            row = dict(policy=k, reads=x, error=e, wrong=int(t[1]), decisions=int(d), tuned=line(x, tr, te),
                       one_ttl=line(x, *curve(O.sum((1, 2)))))
            o = np.argsort(tr)
            j = np.searchsorted(tr[o], x)
            if 0 < j < len(o):
                lo, hi = o[j - 1], o[j]
                row["neighbours"] = [dict(vector=tv[q], reads=tr[q], error=te[q]) for q in (lo, hi)]
                row["share_of_dearer"] = (x - tr[lo]) / (tr[hi] - tr[lo])
            if e > 0 and te[o][::-1].min() <= e <= te.max():
                q = np.argsort(te)
                row["tuned_reads_same_error"] = float(np.interp(e, te[q], tr[q]))
            if k.startswith("once"):
                y = line(x, *curve(T2.sum((1, 2))))
                Tu, Au, R = T2.sum(2), A.sum(1), []
                for pick in draws["entities"]:
                    a = Au[pick].sum(0)
                    z = line(a[2] / a[0], *curve(Tu[:, pick].sum(1)))
                    if not np.isnan(z):
                        R.append(z / (a[1] / a[0]) if a[1] else np.inf)
                R = np.sort(R)
                other = {q: [line(x, np.array([w["other_seeds"][s]["reads_per_decision"] for w in rows]),
                                  np.array([w["other_seeds"][s]["error"] for w in rows])) for s in range(9)] for q, rows in seeds.items()}
                row["phases"] = dict(independent=y, independent_ratio=[float(R[int(.025 * len(R))]), float(R[int(.975 * len(R)) - 1])] if len(R) else None,
                                     other_seeds=other)
                print(name, k, "independent phases %.3f%%" % (100 * y), "ratio", y / e if e else np.inf, row["phases"]["independent_ratio"],
                      "| other seeds", {q: [round(100 * min(v), 3), round(100 * max(v), 3)] for q, v in other.items()})
            for unit, D in draws.items():
                ax = 2 if unit == "entities" else 1
                Tu, Au = T.sum(ax), A.sum(ax - 1)                            # setting x unit x counter, unit x counter
                R, S, miss, zero = [], [], 0, 0
                for pick in D:
                    a, X = Au[pick].sum(0), Tu[:, pick].sum(1)
                    y = line(a[2] / a[0], *curve(X))
                    if np.isnan(y):
                        miss += 1
                        continue
                    S.append(y - a[1] / a[0])
                    if a[1] == 0:
                        zero += 1
                        R.append(np.inf)
                    else:
                        R.append(y / (a[1] / a[0]))
                if R:
                    R = np.sort(R)
                    row[unit] = dict(ratio=[float(R[int(.025 * len(R))]), float(R[int(.975 * len(R)) - 1])],
                                     difference=[float(v) for v in np.quantile(S, [.025, .975])],
                                     outside_range=miss, zero_errors=zero, draws=len(D))
            if name == "beijing":
                q = []
                for s in range(ne):
                    keep = np.arange(ne) != s
                    a = A[keep].sum((0, 1))
                    q.append(line(a[2] / a[0], *curve(T[:, keep].sum((1, 2)))) / max(a[1] / a[0], 1e-12))
                row["leave_one_station_out"] = [float(min(q)), float(max(q))]
            c = {f: int(t[K[f]]) for f in FIELDS}
            row["counts"] = c
            out.append(row)
            if k.split("|")[0] == "once":
                print(name, k, f"reads {x:.3f} error {100 * e:.3f}% tuned {100 * row['tuned']:.3f}% one {100 * row['one_ttl']:.3f}%"
                      f" ratio {row['tuned'] / e if e else np.inf:.1f}", {u: [round(v, 1) for v in row[u]["ratio"]] + [row[u]["outside_range"], row[u]["zero_errors"]]
                      for u in draws if u in row}, {u: [round(100 * v, 2) for v in row[u]["difference"]] for u in draws if u in row},
                      row.get("leave_one_station_out"), "calls %.3f" % (c["calls"] / d), "same error reads", row.get("tuned_reads_same_error"))
                print("    neighbours", [(n["vector"], round(n["reads"], 4), round(100 * n["error"], 4)) for n in row.get("neighbours", [])], row.get("share_of_dearer"))
                r = max(1, c["reused"])
                print("    stale", c["stale"], "left env %.3f%% left box %.3f%%" % (100 * c["left_envelope"] / c["stale"], 100 * c["left_box"] / c["stale"]),
                      "| any left %.3f%% of decisions" % (100 * c["any_left"] / d), "| reused", c["reused"], "any left %.3f%%" % (100 * c["reused_any_left"] / r),
                      "sum left/reused %.3f%%" % (100 * c["reused_left"] / r), "wrong", c["wrong_reused"], "%.3f%%" % (100 * c["wrong_reused"] / r), "| wrong after read", c["wrong"] - c["wrong_reused"],
                      "| envelope: any left", c["any_env"], "reused", c["reused_any_env"], "%.3f%%" % (100 * c["reused_any_env"] / r), "sum/reused %.3f%%" % (100 * c["reused_env"] / r), "| optimistic", c["optimistic"], "| read outside", c["read_outside"], "reopened", c["reopened"], "extra reads", c["extra_reads"], "no cached", c["no_cached"], "rounds", c["rounds"])
        p = {f: int(v) for f, v in zip(FIELDS, rep["push|None"].sum((0, 1)))}
        print(name, "push", {f: p[f] for f in ("decisions", "wrong", "initial", "reports", "polls", "installs")},
              "values, zones and confirmations per decision %.3f" % ((p["reads"] + 2 * p["installs"]) / p["decisions"]))
        extra = dict(push=p, tuned=[dict(vector=v, calls=float(T[j].sum((0, 1))[3] / T[j].sum((0, 1))[0]),
                                         optimistic=int(T[j].sum((0, 1))[5])) for j, v in enumerate(tv)])
        if name == "beijing":                                                # which station carries the errors of 'single'
            for a in ("0.01", "0.002", "0"):
                w = rep[f"single|{a}"][..., 1]
                print("  single", a, {str(e): int(v) for e, v in zip(ents, w.sum(1))}, "by month of the worst", w[w.sum(1).argmax()].tolist())
                extra[f"single_{a}"] = {str(e): v.tolist() for e, v in zip(ents, w)}
        json.dump(dict(rows=out, **extra), open(f"results/compare_{name}.json", "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or ["fdic08", "beijing", "fdic24"])
