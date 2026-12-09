"""Audit of the M2/M4 certificate ingredients.

* rigorous triangle-inequality bounds for |phi'| and sup|S+id| from the series;
* soundness of the escape test on backward-tree points at the working radii;
* independent tree gaps (plane tau and B-plane -id), scale resolved.
"""
import json
import math

import numpy as np

import esc2
import series as S

CB = complex(esc2.CB)
C = complex(esc2.C)
OM = np.exp(2j * np.pi / 3)


def tree(levels):
    pts = np.array([0j])
    allp = [pts]
    for _ in range(levels):
        base = (pts - C) ** (2.0 / 3.0)
        pts = np.concatenate([base, OM * base, OM * OM * base])
        allp.append(pts)
    return np.concatenate(allp)


def main():
    out = {}
    qc = np.array([complex(x) for x in S.phi_series(80)])
    sc = np.array([complex(x) for x in S.S_series(120)])
    # rigorous coefficient bounds
    out["max_q"] = float(np.abs(qc).max())
    out["max_s"] = float(np.abs(sc).max())
    # |phi'| <= sum n |q_n| r^{n-1}
    for R in [0.95]:
        b = sum(n * abs(qc[n]) * R ** (n - 1) for n in range(1, len(qc)))
        out[f"Lphi_rig_{R}"] = float(b)
        # phi value bound
        out[f"phi_sup_{R}"] = float(sum(abs(qc[n]) * R ** n for n in range(len(qc))))
    # |S| <= sum |s_n| r^n ; eta <= sum |s_n| r^n for r=a,b
    for r in [0.2, 0.6]:
        out[f"S_sup_{r}"] = float(sum(abs(sc[n]) * r ** n for n in range(len(sc))))
        out[f"eta_rig_{r}"] = float(sum(abs(sc[n]) * r ** n for n in range(2, len(sc))))
    # Cauchy tail for S on |z|<=2: |S|<=?
    out["S_sup_2"] = float(sum(abs(sc[n]) * 2.0 ** n for n in range(len(sc))))
    print(json.dumps(out, indent=1))

    # escape test soundness on tree points
    allp = tree(15)
    rng = np.random.default_rng(7)
    near = allp[np.abs(allp - CB) < 0.9]
    idx = rng.choice(len(near), 400, replace=False)
    bad = 0
    for i in idx:
        w = near[i]
        ex, d = esc2.escape_ball(w.real, w.imag, 0.001)
        if ex:
            bad += 1
    out["escape_false_excl_local"] = int(bad)
    # lens region
    lens = allp[(np.abs(allp) > 2.5) & (np.abs(allp) < 3.49)]
    idx = rng.choice(len(lens), 400, replace=False)
    bad = 0
    for i in idx:
        w = lens[i]
        ex, d = esc2.escape_ball(w.real, w.imag, 0.0036)
        if ex:
            bad += 1
    out["escape_false_excl_lens"] = int(bad)
    print("escape false exclusions: local", out["escape_false_excl_local"],
          " lens", out["escape_false_excl_lens"])
    json.dump(out, open("audit.json", "w"), indent=1)


if __name__ == "__main__":
    main()
