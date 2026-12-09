"""Resolution of the legacy ball-test inconclusive cells.

The old esc.py (cball, outward floats with a 1e-13 guard) sometimes returned
False ("not excluded") on cells that the double point test excluded.  In the
Arb framework such a cell is simply *kept*: keeping is always sound, and the
cell is included in the cover and in the delta computation.  This script

  * reproduces the phenomenon on a documented random sample;
  * records which of those cells the Arb run kept;
  * subdivides each kept cell into 7 disks of half radius and re-tests, to show
    that subdivision can certify exclusion when desired (it is not needed for
    the final inequalities).
"""
import json
import math
import sys
import os

import numpy as np
from flint import arb, acb

import arb_common as A

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import esc2
import esc

H2 = arb(1) / 500
RC2 = H2 * arb(2).sqrt() / 2
RC2_F = 0.002 / math.sqrt(2)


def subdivide7(centre, rad):
    """Seven disks of radius rad/2 covering B(centre,rad).

    Satellite centres at distance (sqrt3/2) rad; the covering radius of the
    hexagonal patch is rad/2, so the union contains the parent disk.
    """
    out = [(centre, rad / 2)]
    off_r = rad * arb(3).sqrt() / 2
    for k in range(6):
        ang = arb.pi() * k / 3
        out.append((centre + acb(off_r * ang.cos(), off_r * ang.sin()),
                    rad / 2))
    return out


def certify_by_subdivision(centre, rad, depth):
    """True iff depth levels of 7-way subdivision certify exclusion."""
    if depth == 0:
        ex, _, _ = A.escape_disk(centre, rad)
        return bool(ex)
    for c2, r2 in subdivide7(centre, rad):
        if not certify_by_subdivision(c2, r2, depth - 1):
            return False
    return True


def main():
    rng = np.random.default_rng(20261207)
    sample = []
    # 200 random cells in the M2 disk, as in the report's cross-check
    while len(sample) < 200:
        x, y = rng.uniform(-0.5, 0.5, 2)
        if x * x + y * y > 0.25:
            continue
        sample.append((x, y))

    inconclusive = []
    for x, y in sample:
        i = round(x / 0.002)
        j = round(y / 0.002)
        cx = float(A.CB.real.mid()) + i * 0.002
        cy = float(A.CB.imag.mid()) + j * 0.002
        ex_d, _ = esc2.escape_ball(cx, cy, RC2_F)
        Z = esc.cb.ball(cx, cy, RC2_F)
        ex_b, _ = esc.escape(Z)
        if ex_d and not ex_b:
            centre = A.CB + acb(arb(i) * H2, arb(j) * H2)
            ex_a, dep, why = A.escape_disk(centre, RC2)
            sub_depth = None
            if not ex_a:
                for depth in (1, 2, 3):
                    if certify_by_subdivision(centre, RC2, depth):
                        sub_depth = depth
                        break
            inconclusive.append(dict(i=int(i), j=int(j),
                                     double_excluded=bool(ex_d),
                                     cball_excluded=bool(ex_b),
                                     arb_excluded=bool(ex_a),
                                     arb_reason=why,
                                     subdivision_depth=sub_depth,
                                     subdivisions_all_excluded=(
                                         sub_depth is not None),
                                     n_sub=7 ** sub_depth if sub_depth else 0))

    n_double = sum(r["double_excluded"] for r in inconclusive)
    n_arb = sum(r["arb_excluded"] for r in inconclusive)
    n_sub = sum(r["subdivisions_all_excluded"] for r in inconclusive)
    out = dict(sample=len(sample), cball_inconclusive=len(inconclusive),
               of_which_double_excluded=n_double,
               arb_excluded=n_arb, arb_kept=len(inconclusive) - n_arb,
               resolved_by_subdivision=n_sub,
               depth_histogram={str(d): sum(1 for r in inconclusive
                                            if r["subdivision_depth"] == d)
                                for d in (1, 2, 3)},
               still_kept=sum(1 for r in inconclusive
                              if r["subdivision_depth"] is None),
               cells=inconclusive)
    print(json.dumps({k: v for k, v in out.items() if k != "cells"}, indent=1))
    print("first rows:")
    for r in inconclusive[:12]:
        print(" ", r)
    json.dump(out, open("arb_inconclusive.json", "w"), indent=1)


if __name__ == "__main__":
    main()
