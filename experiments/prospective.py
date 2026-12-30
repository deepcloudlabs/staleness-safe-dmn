"""Mixtures of tuned TTLs that are fixed before the test period, and the best ones in hindsight.

compare.py takes the list of tuned settings from the learning period, orders it by the reads in the test period and mixes
the two neighbours so that the expected number of test reads equals that of pull.  Here are two controls.
  fixed      neighbours and share come from the learning period only: the mixture has as many reads there as pull has there
             (select_setting.py, envelopes learned on other entities).  In the test period reads and errors may both differ
  hindsight  the pair of tuned settings with the least errors in the TEST period at the reads of pull.  Not a forecast, but a
             bound: no mixture of two kept settings does better
Bootstrap for the fixed mixture: the same entities for both methods, 2 000 draws."""
import json
import sys

import numpy as np

from replay import ALPHAS


def main(names):
    out = {}
    for name in names:
        rep, tun = (np.load(f"results/{f}_{name}.npz", allow_pickle=False) for f in ("raw", "raw_tuned"))
        tuned = json.load(open(f"results/tuned_{name}.json"))
        learn = json.load(open(f"results/select_{name}.json"))["learning"]
        L = np.array([q["learn_reads"] for q in tuned])
        assert (np.diff(L) > 0).all() and (np.diff([q["learn_error"] for q in tuned]) < 0).all()
        T = np.stack([tun[str(tuple(q["parameter"]))][..., :3].sum(1) for q in tuned]).astype(float)      # setting x entity x counter
        ne = T.shape[1]
        pick = np.random.default_rng(12).integers(0, ne, (2000, ne))
        for a in ALPHAS:
            A = rep[f"once|{a}"][..., :3].sum(1).astype(float)
            t, X = A.sum(0), T.sum(1)
            r, e, tr, te = t[2] / t[0], t[1] / t[0], X[:, 2] / X[:, 0], X[:, 1] / X[:, 0]
            row = dict(pull=dict(reads=r, error=e), learning_reads=learn[f"once|{a}"]["reads"])
            x = row["learning_reads"]
            if L[0] <= x <= L[-1]:
                j = max(1, int(np.searchsorted(L, x)))
                w = float((x - L[j - 1]) / (L[j] - L[j - 1]))
                mix = lambda v: (1 - w) * v[j - 1] + w * v[j]
                S = T[j - 1:j + 1][:, pick].sum(2)                            # 2 x draw x counter
                P = A[pick].sum(1)
                q = ((1 - w) * S[0, :, 1] / S[0, :, 0] + w * S[1, :, 1] / S[1, :, 0])
                with np.errstate(divide="ignore"):
                    R = np.sort(q / (P[:, 1] / P[:, 0]))
                row["fixed"] = dict(pair=[tuned[j - 1]["parameter"], tuned[j]["parameter"]], share=w, reads=mix(tr), error=mix(te),
                                    ratio=mix(te) / e if e else None, interval=[float(R[50]), float(R[1949])] if e else None)
            best = None
            for i in range(len(tr)):
                for k in range(len(tr)):
                    if tr[i] <= r <= tr[k] and tr[i] < tr[k]:
                        w = (r - tr[i]) / (tr[k] - tr[i])
                        v = (1 - w) * te[i] + w * te[k]
                        if best is None or v < best[0]:
                            best = (float(v), tuned[i]["parameter"], tuned[k]["parameter"], float(w))
            if best:
                row["hindsight"] = dict(error=best[0], pair=best[1:3], share=best[3], ratio=best[0] / e if e else None)
            out[f"{name} {a}"] = row
            print(name, a, json.dumps(row))
    json.dump(out, open("results/prospective.json", "w"), indent=1)


if __name__ == "__main__":
    main(sys.argv[1:] or ["fdic08", "beijing"])
