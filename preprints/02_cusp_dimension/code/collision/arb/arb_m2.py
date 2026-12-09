"""M2 certificate with every escape decision certified in Arb.

Stage 1: enumerate the square grid of step h = 0.002 covering
         B(cbar, 0.95); run the rigorous Arb escape test on every ball.
Stage 2: map the kept cells through the Koenigs series phi (Arb coefficients,
         rigorous Cauchy tail) and compute the annulus gap
             delta = dist(B cap A, -B),   A = [0.2, 0.6],
         with rigorous ball distances.
Stage 3: eta = sup_A |S+id| by the triangle bound, and the plane radius
         r0_plane by a uniform (non-sampled) lower bound.
"""
import json
import math
import time

import numpy as np
from flint import arb, acb

import arb_common as A

H = arb(1) / 500                 # 0.002 exactly as a decimal grid step
H_F = 0.002
RC = H * arb(2).sqrt() / 2       # grid covering radius h/sqrt(2) (ball)
RMAX = arb("0.95")
A_LO = arb("0.2")
A_HI = arb("0.6")
NPHI = 140
R_LIP = arb("0.96")              # > RMAX + rc

t_start = time.time()

# ---------------------------------------------------------------------------
# stage 1: cover
# ---------------------------------------------------------------------------
n = int(math.ceil(0.95 / H_F)) + 2
kept = []
tested = 0
excluded = 0
reasons = {}
depths = {}
t0 = time.time()
for i in range(-n, n + 1):
    xoff = arb(i) * H
    for j in range(-n, n + 1):
        yoff = arb(j) * H
        off = acb(xoff, yoff)
        if off.abs_upper() > RMAX + RC:
            continue
        tested += 1
        ex, dep, why = A.escape_disk(A.CB + off, RC)
        if ex:
            excluded += 1
            depths[dep] = depths.get(dep, 0) + 1
        else:
            kept.append((i, j))
            reasons[why] = reasons.get(why, 0) + 1
print(f"M2 stage 1: tested {tested}  excluded {excluded}  kept {len(kept)}")
print(f"  keep reasons: {reasons}")
print(f"  exclude depths: {dict(sorted(depths.items()))}")
print(f"  stage 1 time {time.time()-t0:.1f}s")

kept_arr = np.array(kept, dtype=np.int32)
np.save("m2_kept_ij.npy", kept_arr)

# ---------------------------------------------------------------------------
# stage 2: Koenigs image and annulus gap
# ---------------------------------------------------------------------------
t0 = time.time()
q = A.phi_series(NPHI)
# Lipschitz bound: sum n |q_n| r^(n-1) + Cauchy tail
lphi = arb(0)
for k in range(1, NPHI):
    lphi += k * q[k].abs_upper() * R_LIP ** (k - 1)
lphi += A.phi_der_tail(R_LIP, NPHI)
tail = A.phi_tail(R_LIP, NPHI)
rcB = lphi * RC + tail
print(f"  Lphi <= {lphi}")
print(f"  phi tail <= {tail}")
print(f"  rcB <= {rcB}")

# evaluate phi at all kept cell centres
P = []
for i, j in kept:
    x = acb(arb(int(i)) * H, arb(int(j)) * H)
    # Horner from q[N-1] down; q[0] = 0
    p = q[NPHI - 1]
    for k in range(NPHI - 2, 0, -1):
        p = p * x + q[k]
    p = p * x
    P.append(p)

# double midpoints for the nearest-neighbour search
mid = np.array([[float(p.real.mid()), float(p.imag.mid())] for p in P])
rad = np.array([float(A.acb_rad(p)) for p in P])
rcB_f = float(rcB.upper())
inA = []
for k in range(len(P)):
    r = abs(complex(mid[k, 0], mid[k, 1]))
    if r - rad[k] - rcB_f <= 0.6 and r + rad[k] + rcB_f >= 0.2:
        inA.append(k)
print(f"  cells whose image ball meets A: {len(inA)}")

from scipy.spatial import cKDTree

tree = cKDTree(mid)
delta = arb("10")
arg = None
# nearest-neighbour search: k grows until the k-th midpoint distance cannot
# beat the current rigorous bound
for k in inA:
    target = np.array([-mid[k, 0], -mid[k, 1]])
    kk = 16
    while True:
        d, idx = tree.query(target, k=min(kk, len(mid)))
        d = np.atleast_1d(d)
        idx = np.atleast_1d(idx)
        for dd, j in zip(d, idx):
            lb = (P[k] + P[int(j)]).abs_lower() - 2 * rcB
            if lb < delta:
                delta = lb
                arg = (k, int(j), float(dd))
        # all points beyond the kk-th nearest midpoint are at distance
        # >= d[-1] - (rad[k] + rad_max + 2 rcB) from -P[k]
        guard = rad[k] + rad.max() + 2 * rcB_f
        if float(d[-1]) - guard > float(delta.lower()) + 1e-9 or kk >= len(mid):
            break
        kk *= 4
print(f"  delta = {delta}")
if arg:
    k, j, dd = arg
    print(f"  argmin cell |B|={abs(complex(mid[k,0],mid[k,1])):.6f} "
          f"|B'|={abs(complex(mid[j,0],mid[j,1])):.6f}")
    pair_ij = (int(kept[k][0]), int(kept[k][1]),
               int(kept[j][0]), int(kept[j][1]))
    print(f"  argmin grid indices (i,j,i',j') = {pair_ij}")
else:
    pair_ij = None
print(f"  stage 2 time {time.time()-t0:.1f}s")

# ---------------------------------------------------------------------------
# stage 3: eta and r0
# ---------------------------------------------------------------------------
t0 = time.time()
S = A.S_series(NPHI)
eta = arb(0)
for k in range(2, NPHI):
    eta += S[k].abs_upper() * A_HI ** k
# Cauchy tail for S on |z| <= 0.6, with a rigorous |S| bound on |z| <= 1
M_S = A.S_sup_bound(NPHI)
eta_tail = M_S * A_HI ** NPHI / (1 - A_HI)
eta += eta_tail
print(f"  |S| <= {M_S} on |z|<=1")
print(f"  eta <= {eta}  (tail {eta_tail})")

# r0_plane: uniform bound, no sampling.
# err_phi = sum_{n>=2} |q_n| a^n ; rphi = a - err_phi
err_phi = arb(0)
for k in range(2, NPHI):
    err_phi += q[k].abs_upper() * A_LO ** k
err_phi += A.phi_tail(A_LO, NPHI)
rphi = A_LO - err_phi
# |psi_2(cbar+x)-c| = 3 |(1+x/d)^(2/3)-1| >= 3[(2/3)|y| - (1/9)|y|^2/(1-|y|)]
yabs = rphi / A.D.abs_lower()
r0_plane = 2 * yabs - (arb(1) / 3) * yabs ** 2 / (1 - yabs)
print(f"  err_phi <= {err_phi}")
print(f"  rphi = {rphi}")
print(f"  r0_plane >= {r0_plane}")
print(f"  stage 3 time {time.time()-t0:.1f}s")

# ---------------------------------------------------------------------------
out = {
    "method": "Arb/acb ball arithmetic, python-flint %s, prec %d bits"
              % (__import__("flint").__version__, A.ctx.prec),
    "a": str(A_LO), "b": str(A_HI), "h": str(H), "rmax": str(RMAX),
    "tested": tested, "excluded": excluded, "kept": len(kept),
    "keep_reasons": reasons,
    "exclude_depths": {str(k): v for k, v in sorted(depths.items())},
    "Lphi": str(lphi), "rcB": str(rcB), "phi_tail": str(tail),
    "delta": str(delta), "eta": str(eta), "eta_tail": str(eta_tail),
    "delta_minus_eta": str(delta - eta),
    "S_sup_1": str(M_S),
    "rho": str(A.MU.abs_lower()), "inv_rho": str(1 / A.MU.abs_lower()),
    "err_phi": str(err_phi), "rphi": str(rphi), "r0_plane": str(r0_plane),
    "r0_plane_lower": str(r0_plane.lower()),
    "R_TEST": str(A.R_TEST), "R_ESC": str(A.R_ESC),
    "delta_lower": str(delta.lower()),
    "argmin": pair_ij,
    "runtime_s": time.time() - t_start,
}
print(json.dumps(out, indent=1))
json.dump(out, open("arb_m2_certificate.json", "w"), indent=1)
print(f"TOTAL {time.time()-t_start:.1f}s")
