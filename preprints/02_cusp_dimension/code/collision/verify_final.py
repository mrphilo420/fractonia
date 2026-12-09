"""Final verification: coverage of the kept covers, stability, and constants."""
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
    allp = tree(15)
    rng = np.random.default_rng(11)

    # ---- M2 coverage: tree points near cbar must be near a kept cell ----
    import m2_certify as M2
    cells = M2.cells
    from scipy.spatial import cKDTree
    tr = cKDTree(np.column_stack([cells[:, 0] - CB.real, cells[:, 1] - CB.imag]))
    near = allp[np.abs(allp - CB) < 0.9]
    idx = rng.choice(len(near), 2000, replace=False)
    q = near[idx] - CB
    d, _ = tr.query(np.column_stack([q.real, q.imag]))
    out["m2_cover_max_dist"] = float(d.max())
    out["m2_cover_rc"] = float(M2.rc)
    print("M2 coverage: max dist(tree point, kept centre) =", d.max(),
          " rc =", M2.rc)

    # ---- M4 coverage ----
    import m4_certify as M4
    cells4 = np.load("m4_cells.npy")
    tr4 = cKDTree(cells4)
    lens_pts = allp[(np.abs(allp) > 2.52) & (np.abs(allp) < 3.48)]
    # keep those in the angular sector
    ang = np.angle(lens_pts)
    dd = (ang + np.pi / 3 + np.pi) % (2 * np.pi) - np.pi
    lens_pts = lens_pts[np.abs(dd) < math.radians(30.3)]
    lens_pts = lens_pts[np.abs(lens_pts - C) > 0.076]
    idx = rng.choice(len(lens_pts), 2000, replace=False)
    q = lens_pts[idx]
    d, _ = tr4.query(np.column_stack([q.real, q.imag]))
    out["m4_cover_max_dist"] = float(d.max())
    out["m4_cover_rc"] = float(0.005 / math.sqrt(2))
    print("M4 coverage: max dist =", d.max(), " rc =", 0.005 / math.sqrt(2))

    # ---- tree gap in the M4 region ----
    tr_all = cKDTree(np.column_stack([allp.real, allp.imag]))
    tgt = 2 * C - lens_pts
    d, _ = tr_all.query(np.column_stack([tgt.real, tgt.imag]))
    out["m4_tree_min_gap_full"] = float(d.min())
    print("M4 tree min gap, full tree (depth 15):", d.min())
    # restricted: both points outside D(c,0.072)  (collision pairs must be)
    keep = np.abs(allp - C) > 0.072
    tr_r = cKDTree(np.column_stack([allp[keep].real, allp[keep].imag]))
    lp2 = lens_pts[np.abs(lens_pts - C) > 0.076]
    t2 = 2 * C - lp2
    d2, _ = tr_r.query(np.column_stack([t2.real, t2.imag]))
    out["m4_tree_min_gap_restricted"] = float(d2.min())
    print("M4 tree min gap, both outside D(c,0.072):", d2.min())

    # ---- constants ----
    out["R_esc"] = esc2.RESC
    out["rho"] = abs(complex(S.MU))
    out["rho6"] = abs(complex(S.MU)) ** 6
    out["lens_inner"] = 2 * 3 - esc2.RESC
    out["lens_half_angle_deg"] = math.degrees(math.acos(3 / esc2.RESC))
    print(json.dumps(out, indent=1))
    json.dump(out, open("verify_final.json", "w"), indent=1)


if __name__ == "__main__":
    main()
