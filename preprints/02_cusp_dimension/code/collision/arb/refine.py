"""Two-stage certified refinement of the Arb covers.

Stage A (arb_m2.py / arb_m4.py) runs the coarse Arb escape test on every grid
ball.  Stage B (this script) takes the cells that the legacy double test
excluded but the coarse Arb test kept, and subdivides each into 7 disks of
half radius.  If all sub-disks are certified to escape, the parent cell is
certified to escape and is removed from the cover.  This is a rigorous
two-stage scheme: the coarse stage is a ball bound, the fine stage is a
subdivision; no double-precision decision enters.

The refinement is optional (the coarse cover already suffices); it sharpens
delta and delta_sigma back towards the legacy values.
"""
import json
import math
import sys
import os
import time

import numpy as np
from flint import arb, acb

import arb_common as A

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import esc2

H2 = arb(1) / 500
RC2 = H2 * arb(2).sqrt() / 2
RC2_F = 0.002 / math.sqrt(2)
H4 = arb(1) / 200
RC4 = H4 * arb(2).sqrt() / 2
RC4_F = 0.005 / math.sqrt(2)


def subdivide7(centre, rad):
    """Seven disks of radius rad/2 covering B(centre, rad).

    The satellite centres are at distance (sqrt3/2) rad; the covering radius
    of the resulting hexagonal lattice patch is rad/2, so the union contains
    the parent disk (the worst points are at angle 30 deg on the boundary,
    at distance exactly rad/2 from two satellites).
    """
    out = [(centre, rad / 2)]
    off_r = rad * arb(3).sqrt() / 2
    for k in range(6):
        ang = arb.pi() * k / 3
        out.append((centre + acb(off_r * ang.cos(), off_r * ang.sin()),
                    rad / 2))
    return out


def certify_sub(centre, rad, depth):
    if depth == 0:
        return bool(A.escape_disk(centre, rad)[0])
    return all(certify_sub(c, r, depth - 1) for c, r in subdivide7(centre, rad))


def refine(kept, is_double_excluded, centre_of, rad, maxdepth=3):
    kept_out = []
    refined = 0
    depth_hist = {}
    reasons = {}
    t0 = time.time()
    for cell in kept:
        cell = tuple(int(x) for x in cell)
        if not is_double_excluded(cell):
            kept_out.append(cell)
            continue
        cen = centre_of(cell)
        done = False
        for depth in range(1, maxdepth + 1):
            if certify_sub(cen, rad, depth):
                refined += 1
                depth_hist[depth] = depth_hist.get(depth, 0) + 1
                done = True
                break
        if not done:
            kept_out.append(cell)
            reasons["unresolved"] = reasons.get("unresolved", 0) + 1
    print(f"  refined {refined} of the suspicious cells, kept "
          f"{len(kept_out)}, depth histogram {depth_hist}, "
          f"{time.time()-t0:.1f}s")
    return kept_out, refined, depth_hist


def main():
    out = {}
    # ---- M2 -------------------------------------------------------------
    kept2 = np.load("m2_kept_ij.npy")
    cb_r = float(A.CB.real.mid())
    cb_i = float(A.CB.imag.mid())

    def is_excl2(cell):
        i, j = cell
        ex, _ = esc2.escape_ball(cb_r + i * 0.002, cb_i + j * 0.002, RC2_F)
        return bool(ex)

    def centre2(cell):
        i, j = cell
        return A.CB + acb(arb(i) * H2, arb(j) * H2)

    kept2r, n2, h2 = refine(kept2.tolist(), is_excl2, centre2, RC2)
    np.save("m2_kept_ij_refined.npy", np.array(kept2r, dtype=np.int32))
    out["m2"] = dict(coarse_kept=int(len(kept2)), refined_excluded=int(n2),
                     refined_kept=int(len(kept2r)), depth_histogram=h2)

    # ---- M4 -------------------------------------------------------------
    kept4 = np.load("m4_kept_ij.npy")

    def is_excl4(cell):
        i, j = cell
        ex, _ = esc2.escape_ball(i * 0.005, j * 0.005, RC4_F)
        return bool(ex)

    def centre4(cell):
        i, j = cell
        return acb(arb(i) * H4, arb(j) * H4)

    kept4r, n4, h4 = refine(kept4.tolist(), is_excl4, centre4, RC4)
    np.save("m4_kept_ij_refined.npy", np.array(kept4r, dtype=np.int32))
    out["m4"] = dict(coarse_kept=int(len(kept4)), refined_excluded=int(n4),
                     refined_kept=int(len(kept4r)), depth_histogram=h4)

    print(json.dumps(out, indent=1))
    json.dump(out, open("arb_refine.json", "w"), indent=1)


if __name__ == "__main__":
    main()
