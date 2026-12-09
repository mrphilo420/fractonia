"""M2 certificate (final): gap of B cap A' against -B.

Hypotheses verified/used (see report):
  (H1) B cap D(0,rho R) = mu (B cap D(0,R)) for R <= R*, with R* >= b/rho
  (H2) S = phi tau phi^{-1}, S(0)=0, S'(0)=-1
Computation: escape-test cover of K in a disk around cbar, map by phi,
pairwise disk separation on the fundamental annulus A'=[a,b].
"""
import json
import math
import time

import numpy as np

import esc2
import series as S

CB = complex(esc2.CB)
A_LO, A_HI = 0.20, 0.60
H = 0.002
RMAX = 0.95
RHO = abs(complex(S.MU))
GUARD = 1.0000002

t0 = time.time()
rc = H / math.sqrt(2)
n = int(math.ceil(RMAX / H)) + 2
cells = []
tested = 0
for i in range(-n, n + 1):
    x = CB.real + i * H
    for j in range(-n, n + 1):
        y = CB.imag + j * H
        r = math.hypot(x - CB.real, y - CB.imag)
        if r > RMAX + rc:
            continue
        tested += 1
        ex, d = esc2.escape_ball(x, y, rc)
        if not ex:
            cells.append((x, y))
cells = np.array(cells)
print(f"disk cover: tested {tested}, kept {len(cells)}, {time.time()-t0:.1f}s")

qc = np.array([complex(x) for x in S.phi_series(80)])
z = cells[:, 0] + 1j * cells[:, 1] - CB
B = np.polyval(qc[::-1], z)

# Lipschitz bound of phi on the covered disk
dqc = np.array([n_ * qc[n_] for n_ in range(1, len(qc))])
LPHI = 0.0
for th in range(0, 360, 2):
    zz = RMAX * np.exp(1j * th * np.pi / 180)
    LPHI = max(LPHI, abs(complex(np.polyval(dqc[::-1], zz))))
LPHI *= 1.0005
tail = abs(qc[-1]) * RMAX ** 80 / (1 - RMAX / 5.0) * 2
rcB = LPHI * rc + tail
print(f"Lphi <= {LPHI:.6f}, rcB <= {rcB:.3e}, tail {tail:.1e}")

from scipy.spatial import cKDTree

tree = cKDTree(np.column_stack([B.real, B.imag]))
m = (np.abs(B) >= A_LO - rcB) & (np.abs(B) <= A_HI + rcB)
print("cells intersecting A':", int(m.sum()))
delta = 1e9
arg = None
for i in np.where(m)[0]:
    zi = B[i]
    idxs = tree.query_ball_point([-zi.real, -zi.imag], 0.5 + 2 * rcB)
    for j in idxs:
        d = abs(zi + B[j]) - 2 * rcB
        if d < delta:
            delta = d
            arg = (i, j)
print(f"delta = {delta:.6f}  at pair |z|={abs(B[arg[0]]):.5f} "
      f"|z'|={abs(B[arg[1]]):.5f}")

sc = np.array([complex(x) for x in S.S_series(120)])
eta = 0.0
for th in range(0, 3600, 2):
    for r in np.linspace(A_LO, A_HI, 25):
        zz = r * np.exp(1j * th * np.pi / 1800)
        eta = max(eta, abs(complex(np.polyval(sc[::-1], zz)) + zz))
print(f"eta = sup|S+id| on A' = {eta:.6f}  (series 120 terms)")
print(f"delta - eta = {delta - eta:.6f}")

# plane radius of the M2 disk: phi^{-1}(D(0,a)) contains D(cbar, a - err)
err_phi = sum(abs(qc[n]) * A_LO ** n for n in range(2, len(qc)))
rphi = A_LO - err_phi
import cmath
mn = 1e9
for th in range(0, 360000, 5):
    x = rphi * cmath.exp(1j * th * math.pi / 180000)
    v = complex(S.OM) ** 2 * (complex(S.CB) + x - complex(S.C)) ** (2.0 / 3.0)
    mn = min(mn, abs(v - complex(S.C)))
out = dict(a=A_LO, b=A_HI, h=H, rmax=RMAX, kept=int(len(cells)),
           tested=tested, Lphi=LPHI, rcB=rcB, delta=delta, eta=eta,
           rho=RHO, r0=RHO * A_LO, ratio=A_HI / A_LO,
           inv_rho=1 / RHO, err_phi=err_phi, rphi=rphi, r0_plane=mn)
print(json.dumps(out, indent=1))
json.dump(out, open("m2_certificate.json", "w"), indent=1)
