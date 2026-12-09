"""Recompute delta, eta, delta_sigma from a given Arb kept set.

With no arguments this uses the refined sets (`m2_kept_ij_refined.npy`,
`m4_kept_ij_refined.npy`) and writes `arb_m2_refined.json`,
`arb_m4_refined.json`.  Optional arguments select other sets, e.g. the legacy
double kept sets:

  python3 recompute_refined.py m2_kept_ij_legacy.npy arb_m2_legacy_set.json \\
      m4_kept_ij_legacy.npy arb_m4_legacy_set.json

The refinement (refine.py) certifies the exclusion of most cells that the
coarse Arb test kept but the legacy double test excluded; a few extra cells
remain kept and are included in the constants.  This script re-derives the
constants on whatever kept set is supplied.
"""
import json
import math
import sys
import time

import numpy as np
from flint import arb, acb

import arb_common as A

M2_IN = sys.argv[1] if len(sys.argv) > 1 else "m2_kept_ij_refined.npy"
M2_OUT = sys.argv[2] if len(sys.argv) > 2 else "arb_m2_refined.json"
M4_IN = sys.argv[3] if len(sys.argv) > 3 else "m4_kept_ij_refined.npy"
M4_OUT = sys.argv[4] if len(sys.argv) > 4 else "arb_m4_refined.json"

H2 = arb(1) / 500
RC2 = H2 * arb(2).sqrt() / 2
H4 = arb(1) / 200
RC4 = H4 * arb(2).sqrt() / 2
A_LO = arb("0.2")
A_HI = arb("0.6")
NPHI = 140
R_LIP = arb("0.96")

t0 = time.time()

# ---------------------------------------------------------------------------
# M2
# ---------------------------------------------------------------------------
kept2 = np.load(M2_IN)
q = A.phi_series(NPHI)
lphi = arb(0)
for k in range(1, NPHI):
    lphi += k * q[k].abs_upper() * R_LIP ** (k - 1)
lphi += A.phi_der_tail(R_LIP, NPHI)
tail = A.phi_tail(R_LIP, NPHI)
rcB = lphi * RC2 + tail

P = []
for i, j in kept2:
    x = acb(arb(int(i)) * H2, arb(int(j)) * H2)
    p = q[NPHI - 1]
    for k in range(NPHI - 2, 0, -1):
        p = p * x + q[k]
    P.append(p * x)
mid = np.array([[float(p.real.mid()), float(p.imag.mid())] for p in P])
rad = np.array([float(A.acb_rad(p)) for p in P])
rcB_f = float(rcB.upper())
from scipy.spatial import cKDTree
tree = cKDTree(mid)
inA = [k for k in range(len(P))
       if abs(complex(*mid[k])) - rad[k] - rcB_f <= float(A_HI)
       and abs(complex(*mid[k])) + rad[k] + rcB_f >= float(A_LO)]
delta = arb("10")
arg = None
for k in inA:
    target = -mid[k]
    kk = 16
    while True:
        d, idx = tree.query(target, k=min(kk, len(mid)))
        d = np.atleast_1d(d)
        idx = np.atleast_1d(idx)
        for dd, j in zip(d, idx):
            lb = (P[k] + P[int(j)]).abs_lower() - 2 * rcB
            if lb < delta:
                delta = lb
                arg = (k, int(j))
        guard = rad[k] + rad.max() + 2 * rcB_f
        if float(d[-1]) - guard > float(delta.lower()) + 1e-9 or kk >= len(mid):
            break
        kk *= 4
print(f"refined M2: kept {len(kept2)}  cells in A {len(inA)}  delta = {delta}")
if arg:
    print("  argmin |B|", abs(complex(*mid[arg[0]])),
          "|B'|", abs(complex(*mid[arg[1]])),
          "grid", tuple(int(x) for x in kept2[arg[0]]),
          tuple(int(x) for x in kept2[arg[1]]))

# eta
S = A.S_series(NPHI)
eta = arb(0)
for k in range(2, NPHI):
    eta += S[k].abs_upper() * A_HI ** k
M_S = A.S_sup_bound(NPHI)
eta += M_S * A_HI ** NPHI / (1 - A_HI)

# r0_plane
err_phi = arb(0)
for k in range(2, NPHI):
    err_phi += q[k].abs_upper() * A_LO ** k
err_phi += A.phi_tail(A_LO, NPHI)
rphi = A_LO - err_phi
yabs = rphi / A.D.abs_lower()
r0_plane = 2 * yabs - (arb(1) / 3) * yabs ** 2 / (1 - yabs)
print(f"refined M2: eta = {eta}  delta-eta = {delta-eta}  r0 = {r0_plane}")

m2 = dict(kept=int(len(kept2)), cells_in_A=int(len(inA)),
          Lphi=str(lphi), rcB=str(rcB), delta=str(delta),
          delta_lower=str(delta.lower()), eta=str(eta),
          delta_minus_eta=str(delta - eta),
          S_sup_1=str(M_S), err_phi=str(err_phi), rphi=str(rphi),
          r0_plane=str(r0_plane), r0_plane_lower=str(r0_plane.lower()),
          argmin=[int(x) for x in kept2[arg[0]]] +
                 [int(x) for x in kept2[arg[1]]] if arg else None,
          runtime_s=time.time() - t0)
json.dump(m2, open(M2_OUT, "w"), indent=1)

# ---------------------------------------------------------------------------
# M4
# ---------------------------------------------------------------------------
t1 = time.time()
kept4 = np.load(M4_IN)
mid4 = np.array([[float(i) * 0.005, float(j) * 0.005] for i, j in kept4])
tree4 = cKDTree(mid4)
rc4_f = float(RC4.upper())
delta4 = arb("10")
arg4 = None
for k in range(len(kept4)):
    i, j = int(kept4[k][0]), int(kept4[k][1])
    target = np.array([2 * float(A.C.real.mid()) - mid4[k, 0],
                       2 * float(A.C.imag.mid()) - mid4[k, 1]])
    kk = 16
    while True:
        d, idx = tree4.query(target, k=min(kk, len(mid4)))
        d = np.atleast_1d(d)
        idx = np.atleast_1d(idx)
        for dd, jj in zip(d, idx):
            jj = int(jj)
            zi = acb(arb(i) * H4, arb(j) * H4)
            zj = acb(arb(int(kept4[jj][0])) * H4,
                     arb(int(kept4[jj][1])) * H4)
            lb = (2 * A.C - zi - zj).abs_lower() - 2 * RC4
            if lb < delta4:
                delta4 = lb
                arg4 = (k, jj)
        guard = 2 * rc4_f + 2 * float(A.acb_rad(A.C))
        if float(d[-1]) - guard > float(delta4.lower()) + 1e-9 or kk >= len(mid4):
            break
        kk *= 4
print(f"refined M4: kept {len(kept4)}  delta_sigma = {delta4}")
if arg4:
    print("  argmin grid", tuple(int(x) for x in kept4[arg4[0]]),
          tuple(int(x) for x in kept4[arg4[1]]))
m4 = dict(kept=int(len(kept4)), delta_sigma=str(delta4),
          delta_sigma_lower=str(delta4.lower()),
          argmin=[int(x) for x in kept4[arg4[0]]] +
                 [int(x) for x in kept4[arg4[1]]] if arg4 else None,
          runtime_s=time.time() - t1)
json.dump(m4, open(M4_OUT, "w"), indent=1)
print(json.dumps(dict(m2=dict(delta=m2["delta"], eta=m2["eta"],
                              delta_minus_eta=m2["delta_minus_eta"],
                              r0=m2["r0_plane"]), m4=m4), indent=1))
print(f"TOTAL {time.time()-t0:.1f}s")
