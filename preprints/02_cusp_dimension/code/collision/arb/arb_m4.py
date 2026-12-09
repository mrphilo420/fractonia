"""M4 certificate with every escape decision certified in Arb.

The a priori lens L = B(0,R_esc) cap B(2c,R_esc) is contained in the sector
2.520 <= |w| <= 3.480, |arg w + pi/3| <= 30.3 deg.  We cover that sector,
minus D(c,0.0755), by grid balls of radius h/sqrt(2), h = 0.005.  Each ball is
escape-tested in Arb.  The kept balls cover K in the region; pairwise
reflection separation gives delta_sigma = min |2c - z_i - z_j| - 2 r_c.
"""
import json
import math
import time

import numpy as np
from flint import arb, acb

import arb_common as A

H = arb(1) / 200                  # 0.005
H_F = 0.005
RC = H * arb(2).sqrt() / 2
R0 = arb("0.0755")                # M2 output used by the assembly
RMIN = arb("2.520")
RMAX = arb("3.480")
HALF = arb("30.3") * arb.pi() / 180
ANG = -arb.pi() / 3

t_start = time.time()
n = int(math.ceil(2 * 3.48 / H_F)) + 2


def in_lens_loose(cx, cy):
    """Generous membership test; only used to *include* cells."""
    r = (cx * cx + cy * cy).sqrt()
    if r.lower() > (RMAX + 2 * RC).upper():
        return False
    if r.upper() < (RMIN - 2 * RC).lower():
        return False
    # angle relative to -pi/3
    ang = acb(cx, cy).arg()
    d = ang - ANG
    # reduce to (-pi,pi]
    two_pi = 2 * arb.pi()
    while d.lower() > arb.pi():
        d -= two_pi
    while d.upper() <= -arb.pi():
        d += two_pi
    # angular pad 2 rc / 2.5 rad, generous
    return d.abs_upper() <= HALF + 2 * RC / arb("2.5")


kept = []
tested_ij = []
tested = 0
excluded = 0
skipped_disk = 0
reasons = {}
depths = {}
t0 = time.time()
for i in range(-n, n + 1):
    cx = arb(i) * H
    for j in range(-n, n + 1):
        cy = arb(j) * H
        if not in_lens_loose(cx, cy):
            continue
        centre = acb(cx, cy)
        # skip only if the whole ball is strictly inside D(c,R0)
        if (centre - A.C).abs_upper() + RC < R0:
            skipped_disk += 1
            continue
        tested += 1
        tested_ij.append((i, j))
        ex, dep, why = A.escape_disk(centre, RC)
        if ex:
            excluded += 1
            depths[dep] = depths.get(dep, 0) + 1
        else:
            kept.append((i, j))
            reasons[why] = reasons.get(why, 0) + 1

print(f"M4: tested {tested}  excluded {excluded}  kept {len(kept)}  "
      f"skipped-in-disk {skipped_disk}")
print(f"  keep reasons: {reasons}")
print(f"  exclude depths: {dict(sorted(depths.items()))}")
print(f"  stage 1 time {time.time()-t0:.1f}s")

kept_arr = np.array(kept, dtype=np.int32)
np.save("m4_kept_ij.npy", kept_arr)
np.save("m4_tested_ij.npy", np.array(tested_ij, dtype=np.int32))

# ---------------------------------------------------------------------------
# pairwise reflection separation
# ---------------------------------------------------------------------------
t0 = time.time()
mid = np.array([[float(i) * H_F, float(j) * H_F] for i, j in kept])
rc_f = float(RC.upper())
from scipy.spatial import cKDTree

tree = cKDTree(mid)

delta = arb("10")
arg = None
for k in range(len(kept)):
    i, j = kept[k]
    target = np.array([2 * float(A.C.real.mid()) - mid[k, 0],
                       2 * float(A.C.imag.mid()) - mid[k, 1]])
    kk = 16
    while True:
        d, idx = tree.query(target, k=min(kk, len(mid)))
        d = np.atleast_1d(d)
        idx = np.atleast_1d(idx)
        for dd, jj in zip(d, idx):
            zj = acb(arb(int(kept[jj][0])) * H, arb(int(kept[jj][1])) * H)
            zi = acb(arb(i) * H, arb(j) * H)
            lb = (2 * A.C - zi - zj).abs_lower() - 2 * RC
            if lb < delta:
                delta = lb
                arg = (k, int(jj), float(dd))
        # unseen midpoints are at distance >= d[-1]; allow for cell radius
        # and the ball radius of 2c
        guard = 2 * rc_f + 2 * float(A.acb_rad(A.C))
        if float(d[-1]) - guard > float(delta.lower()) + 1e-9 or kk >= len(mid):
            break
        kk *= 4

print(f"  delta_sigma = {delta}")
if arg:
    k, jj, dd = arg
    zi = complex(mid[k][0] - float(A.C.real.mid()),
                 mid[k][1] - float(A.C.imag.mid()))
    zj = complex(mid[jj][0] - float(A.C.real.mid()),
                 mid[jj][1] - float(A.C.imag.mid()))
    print(f"  argmin |w-c|={abs(zi):.6f}  |w'-c|={abs(zj):.6f}")
print(f"  stage 2 time {time.time()-t0:.1f}s")

out = {
    "method": "Arb/acb ball arithmetic, python-flint %s, prec %d bits"
              % (__import__("flint").__version__, A.ctx.prec),
    "h": str(H), "r0": str(R0), "rmin": str(RMIN), "rmax": str(RMAX),
    "half_angle_deg": "30.3",
    "tested": tested, "excluded": excluded, "kept": len(kept),
    "skipped_in_disk": skipped_disk,
    "keep_reasons": reasons,
    "exclude_depths": {str(k): v for k, v in sorted(depths.items())},
    "delta_sigma": str(delta),
    "delta_sigma_lower": str(delta.lower()),
    "R_TEST": str(A.R_TEST), "R_ESC": str(A.R_ESC),
    "runtime_s": time.time() - t_start,
}
print(json.dumps(out, indent=1))
json.dump(out, open("arb_m4_certificate.json", "w"), indent=1)
print(f"TOTAL {time.time()-t_start:.1f}s")
