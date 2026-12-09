"""Independent checks of the Arb certificates.

* constant/lens bracketing;
* grid-cover sampling (every point of the target region is within r_c of a
  tested centre);
* independent nearest-neighbour recomputation of delta (M2) and delta_sigma
  (M4), plus rigorous re-evaluation of the 200 most dangerous rows;
* comparison of the Arb decisions with the legacy double escape test;
* final inequality checks.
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

OUT = {}


def load(fn):
    return json.load(open(fn))


# ---------------------------------------------------------------------------
# 1. constants and lens inclusion
# ---------------------------------------------------------------------------
assert A._g(A.R_LO) < 0 < A._g(A.R_HI)
assert A._g(A.R_TEST) > 0
lens_ok = (A.LENS_INNER > arb("2.52")) and (A.LENS_OUTER < arb("3.48"))
angle_ok = A.LENS_HALF_ANGLE < arb("30.3") * arb.pi() / 180
assert lens_ok and angle_ok
OUT["lens_inner"] = str(A.LENS_INNER)
OUT["lens_outer"] = str(A.LENS_OUTER)
OUT["lens_half_angle_deg"] = str(A.LENS_HALF_ANGLE * 180 / arb.pi())
print("lens inclusion: ok", OUT["lens_inner"], OUT["lens_outer"],
      OUT["lens_half_angle_deg"])

# ---------------------------------------------------------------------------
# 2. M2 cover sampling and delta recomputation
# ---------------------------------------------------------------------------
H2 = arb(1) / 500
RC2 = H2 * arb(2).sqrt() / 2
RMAX2 = arb("0.95")
rng = np.random.default_rng(20261207)
# nearest grid centre to random points in B(cbar,0.95)
n = int(math.ceil(0.95 / 0.002)) + 2
pts = []
while len(pts) < 20000:
    x, y = rng.uniform(-0.95, 0.95, 2)
    if x * x + y * y <= 0.95 ** 2:
        pts.append((x, y))
maxd = 0.0
for x, y in pts:
    i = round(x / 0.002)
    j = round(y / 0.002)
    assert abs(i * 0.002) <= 0.95 + float(RC2.upper()) + 1e-12
    maxd = max(maxd, math.hypot(x - i * 0.002, y - j * 0.002))
OUT["m2_cover_sample_max_dist"] = maxd
OUT["m2_cover_rc"] = float(RC2.upper())
assert maxd <= float(RC2.upper())
print("M2 cover sampling: max dist", maxd, "<= rc", float(RC2.upper()))

# M4 cover sampling: target sector minus D(c,0.0755)
H4 = 0.005
RC4A = arb(1) / 200 * arb(2).sqrt() / 2
RC4 = float(RC4A.upper())
n4 = int(math.ceil(2 * 3.48 / H4)) + 2
cx0 = float(A.C.real.mid())
cy0 = float(A.C.imag.mid())
maxd4 = 0.0
cnt = 0
for _ in range(200000):
    x, y = rng.uniform(-3.48, 3.48, 2)
    r = math.hypot(x, y)
    if r < 2.52 or r > 3.48:
        continue
    ang = math.atan2(y, x)
    d = (ang + math.pi / 3 + math.pi) % (2 * math.pi) - math.pi
    if abs(d) > math.radians(30.3):
        continue
    if math.hypot(x - cx0, y - cy0) < 0.0755:
        continue
    i = round(x / H4)
    j = round(y / H4)
    dd = math.hypot(x - i * H4, y - j * H4)
    maxd4 = max(maxd4, dd)
    cnt += 1
    if cnt >= 20000:
        break
OUT["m4_cover_sample_max_dist"] = maxd4
OUT["m4_cover_rc"] = RC4
assert maxd4 <= RC4
print("M4 cover sampling: max dist", maxd4, "<= rc", RC4)

# ---------------------------------------------------------------------------
# 3. independent delta recomputation
# ---------------------------------------------------------------------------
NPHI = 140
q = A.phi_series(NPHI)
lphi = arb(0)
for k in range(1, NPHI):
    lphi += k * q[k].abs_upper() * arb("0.96") ** (k - 1)
lphi += A.phi_der_tail(arb("0.96"), NPHI)
rcB = lphi * RC2 + A.phi_tail(arb("0.96"), NPHI)

kept2 = np.load("m2_kept_ij.npy")
P2 = []
for i, j in kept2:
    x = acb(arb(int(i)) * H2, arb(int(j)) * H2)
    p = q[NPHI - 1]
    for k in range(NPHI - 2, 0, -1):
        p = p * x + q[k]
    P2.append(p * x)
mid2 = np.array([[float(p.real.mid()), float(p.imag.mid())] for p in P2])
rad2 = np.array([float(A.acb_rad(p)) for p in P2])
rcB_f = float(rcB.upper())
from scipy.spatial import cKDTree
tree2 = cKDTree(mid2)
inA = [k for k in range(len(P2))
       if abs(complex(*mid2[k])) - rad2[k] - rcB_f <= 0.6
       and abs(complex(*mid2[k])) + rad2[k] + rcB_f >= 0.2]
# nearest-neighbour double distances
d1, j1 = tree2.query(-mid2[inA], k=1)
d1 = np.atleast_1d(d1)
j1 = np.atleast_1d(j1)
order = np.argsort(d1)
print("independent double min |B+B'| =", d1[order[0]],
      " -> delta ~", d1[order[0]] - 2 * rcB_f)
# rigorous re-evaluation of the 200 most dangerous rows
best = arb("10")
bestpair = None
for idx in order[:200]:
    k = inA[idx]
    target = -mid2[k]
    kk = 512
    d, jj = tree2.query(target, k=min(kk, len(mid2)))
    d = np.atleast_1d(d)
    jj = np.atleast_1d(jj)
    for dd, j in zip(d, jj):
        lb = (P2[k] + P2[int(j)]).abs_lower() - 2 * rcB
        if lb < best:
            best = lb
            bestpair = (int(kept2[k][0]), int(kept2[k][1]),
                        int(kept2[int(j)][0]), int(kept2[int(j)][1]))
    # completeness of the 512 nearest for this row
    guard = rad2[k] + rad2.max() + 2 * rcB_f
    assert float(d[-1]) - guard > float(best.lower()) + 1e-9 or kk >= len(mid2), \
        "row needs more neighbours"
OUT["m2_delta_check"] = str(best)
OUT["m2_delta_check_pair"] = bestpair
print("M2 delta independent (rigorous, top 200 rows) =", best,
      "pair", bestpair)

# M4 delta_sigma
kept4 = np.load("m4_kept_ij.npy")
mid4 = np.array([[float(i) * H4, float(j) * H4] for i, j in kept4])
tree4 = cKDTree(mid4)
d4, j4 = tree4.query(2 * np.array([cx0, cy0]) - mid4, k=1)
d4 = np.atleast_1d(d4)
j4 = np.atleast_1d(j4)
order4 = np.argsort(d4)
print("independent double min |2c-z-z'| =", d4[order4[0]],
      " -> delta_sigma ~", d4[order4[0]] - 2 * RC4)
best4 = arb("10")
bestpair4 = None
for idx in order4[:200]:
    k = int(idx)
    target = 2 * np.array([cx0, cy0]) - mid4[k]
    kk = 1024
    d, jj = tree4.query(target, k=min(kk, len(mid4)))
    d = np.atleast_1d(d)
    jj = np.atleast_1d(jj)
    zi = acb(arb(int(kept4[k][0])) * H4, arb(int(kept4[k][1])) * H4)
    for dd, j in zip(d, jj):
        zj = acb(arb(int(kept4[int(j)][0])) * H4,
                 arb(int(kept4[int(j)][1])) * H4)
        lb = (2 * A.C - zi - zj).abs_lower() - 2 * RC4A
        if lb < best4:
            best4 = lb
            bestpair4 = (int(kept4[k][0]), int(kept4[k][1]),
                         int(kept4[int(j)][0]), int(kept4[int(j)][1]))
    guard = 2 * RC4 + 2 * float(A.acb_rad(A.C))
    if not (float(d[-1]) - guard > float(best4.lower()) or kk >= len(mid4)):
        print("  warning: M4 row", k, "may need more neighbours")
OUT["m4_delta_check"] = str(best4)
OUT["m4_delta_check_pair"] = bestpair4
print("M4 delta_sigma independent (rigorous, top 200 rows) =", best4,
      "pair", bestpair4)

# ---------------------------------------------------------------------------
# 4. legacy double vs Arb decisions
# ---------------------------------------------------------------------------
import esc2

t0 = time.time()
kept_set = set((int(i), int(j)) for i, j in kept2)
dbl = 0
both = 0
arb_only = 0
dbl_only = 0
for i in range(-n, n + 1):
    for j in range(-n, n + 1):
        if math.hypot(i * 0.002, j * 0.002) > 0.95 + 0.002 / math.sqrt(2):
            continue
        ex, _ = esc2.escape_ball(
            float(A.CB.real.mid()) + i * 0.002,
            float(A.CB.imag.mid()) + j * 0.002, 0.002 / math.sqrt(2))
        ink = (i, j) in kept_set
        if ex and ink:
            arb_only += 1
        elif (not ex) and (not ink):
            dbl_only += 1
        elif ex and not ink:
            both += 1
        else:
            dbl += 1
OUT["m2_double_vs_arb"] = dict(both_excluded=both, arb_kept_double_excl=arb_only,
                               arb_excl_double_kept=dbl_only,
                               both_kept=dbl)
print("M2 double vs Arb:", OUT["m2_double_vs_arb"], f"{time.time()-t0:.1f}s")

t0 = time.time()
kept_set4 = set((int(i), int(j)) for i, j in kept4)
both = arb_only = dbl_only = dbl = 0
for i in range(-n4, n4 + 1):
    for j in range(-n4, n4 + 1):
        x, y = i * H4, j * H4
        r = math.hypot(x, y)
        if r < 2.52 - 2 * RC4 or r > 3.48 + 2 * RC4:
            continue
        ang = math.atan2(y, x)
        d = (ang + math.pi / 3 + math.pi) % (2 * math.pi) - math.pi
        if abs(d) > math.radians(30.3) + 2 * RC4 / 2.5:
            continue
        if math.hypot(x - cx0, y - cy0) + RC4 < 0.0755:
            continue
        ex, _ = esc2.escape_ball(x, y, RC4)
        ink = (i, j) in kept_set4
        if ex and ink:
            arb_only += 1
        elif (not ex) and (not ink):
            dbl_only += 1
        elif ex and not ink:
            both += 1
        else:
            dbl += 1
OUT["m4_double_vs_arb"] = dict(both_excluded=both, arb_kept_double_excl=arb_only,
                               arb_excl_double_kept=dbl_only,
                               both_kept=dbl)
print("M4 double vs Arb:", OUT["m4_double_vs_arb"], f"{time.time()-t0:.1f}s")

# ---------------------------------------------------------------------------
# 5. final inequalities against the stored certificates
# ---------------------------------------------------------------------------
m2c = load("arb_m2_certificate.json")
m4c = load("arb_m4_certificate.json")
assert arb(m2c["delta_lower"]) > arb(m2c["eta"])
assert arb(m4c["delta_sigma_lower"]) > 0
assert arb(m2c["r0_plane_lower"]) > arb("0.0755")
OUT["m2_delta_gt_eta"] = True
OUT["m4_delta_gt_0"] = True
OUT["r0_gt_0.0755"] = True
print("FINAL INEQUALITIES (coarse): delta > eta, delta_sigma > 0, "
      "r0 > 0.0755  -- OK")

# ---------------------------------------------------------------------------
# 6. refined two-stage certificate
# ---------------------------------------------------------------------------
m2r = load("arb_m2_refined.json")
m4r = load("arb_m4_refined.json")
ref = load("arb_refine.json")
assert arb(m2r["delta_lower"]) > arb(m2r["eta"])
assert arb(m4r["delta_sigma_lower"]) > 0
assert arb(m2r["r0_plane_lower"]) > arb("0.0755")
k2c = set(map(tuple, np.load("m2_kept_ij.npy").tolist()))
k2r = set(map(tuple, np.load("m2_kept_ij_refined.npy").tolist()))
k4c = set(map(tuple, np.load("m4_kept_ij.npy").tolist()))
k4r = set(map(tuple, np.load("m4_kept_ij_refined.npy").tolist()))
assert k2r <= k2c and k4r <= k4c
assert len(k2r) == ref["m2"]["refined_kept"]
assert len(k4r) == ref["m4"]["refined_kept"]
assert sum(ref["m2"]["depth_histogram"].values()) == ref["m2"]["refined_excluded"]
assert sum(ref["m4"]["depth_histogram"].values()) == ref["m4"]["refined_excluded"]
OUT["refined"] = dict(
    m2_delta=str(m2r["delta_lower"]), m2_eta=str(m2r["eta"]),
    m2_delta_minus_eta=str(arb(m2r["delta_lower"]) - arb(m2r["eta"])),
    m4_delta_sigma=str(m4r["delta_sigma_lower"]),
    r0_plane=str(m2r["r0_plane_lower"]),
    m2_kept=len(k2r), m4_kept=len(k4r),
    m2_refined_excluded=ref["m2"]["refined_excluded"],
    m4_refined_excluded=ref["m4"]["refined_excluded"],
    m2_remaining_extra=ref["m2"]["refined_kept"] - 41569,
    m4_remaining_extra=ref["m4"]["refined_kept"] - 8177,
)
print("REFINED INEQUALITIES: delta > eta, delta_sigma > 0, r0 > 0.0755 -- OK")
print("  refined M2 delta =", m2r["delta_lower"], " eta =", m2r["eta"])
print("  refined M4 delta_sigma =", m4r["delta_sigma_lower"])

# independent recomputation of the refined delta / delta_sigma
P2r = []
for i, j in k2r:
    x = acb(arb(int(i)) * H2, arb(int(j)) * H2)
    p = q[NPHI - 1]
    for k in range(NPHI - 2, 0, -1):
        p = p * x + q[k]
    P2r.append(p * x)
mid2r = np.array([[float(p.real.mid()), float(p.imag.mid())] for p in P2r])
rad2r = np.array([float(A.acb_rad(p)) for p in P2r])
tree2r = cKDTree(mid2r)
inAr = [k for k in range(len(P2r))
        if abs(complex(*mid2r[k])) - rad2r[k] - rcB_f <= 0.6
        and abs(complex(*mid2r[k])) + rad2r[k] + rcB_f >= 0.2]
d1r, j1r = tree2r.query(-mid2r[inAr], k=1)
d1r = np.atleast_1d(d1r)
order2r = np.argsort(d1r)
best2r = arb("10")
for idx in order2r[:200]:
    k = inAr[idx]
    d, jj = tree2r.query(-mid2r[k], k=min(1024, len(mid2r)))
    d = np.atleast_1d(d)
    jj = np.atleast_1d(jj)
    for dd, j in zip(d, jj):
        lb = (P2r[k] + P2r[int(j)]).abs_lower() - 2 * rcB
        if lb < best2r:
            best2r = lb
print("independent refined M2 delta (top 200 rows) =", best2r)
assert abs(float(best2r.lower()) - float(arb(m2r["delta_lower"]).lower())) < 1e-12
OUT["refined"]["m2_delta_check"] = str(best2r)

mid4r = np.array([[float(i) * 0.005, float(j) * 0.005] for i, j in k4r])
k4r_list = list(k4r)
tree4r = cKDTree(mid4r)
d4r, j4r = tree4r.query(2 * np.array([cx0, cy0]) - mid4r, k=1)
d4r = np.atleast_1d(d4r)
order4r = np.argsort(d4r)
best4r = arb("10")
for idx in order4r[:200]:
    k = int(idx)
    d, jj = tree4r.query(2 * np.array([cx0, cy0]) - mid4r[k],
                         k=min(1024, len(mid4r)))
    d = np.atleast_1d(d)
    jj = np.atleast_1d(jj)
    zi = acb(arb(int(k4r_list[k][0])) * H4,
             arb(int(k4r_list[k][1])) * H4)
    for dd, j in zip(d, jj):
        zj = acb(arb(int(k4r_list[int(j)][0])) * H4,
                 arb(int(k4r_list[int(j)][1])) * H4)
        lb = (2 * A.C - zi - zj).abs_lower() - 2 * RC4A
        if lb < best4r:
            best4r = lb
print("independent refined M4 delta_sigma (top 200 rows) =", best4r)
assert abs(float(best4r.lower()) - float(arb(m4r["delta_sigma_lower"]).lower())) < 1e-12
OUT["refined"]["m4_delta_check"] = str(best4r)

# legacy-set cross-check (Arb distances on the exact double kept sets)
leg2 = load("arb_m2_legacy_set.json")
leg4 = load("arb_m4_legacy_set.json")
assert leg2["kept"] == 41569 and leg4["kept"] == 8177
assert arb(leg2["delta_lower"]) > arb(leg2["eta"])
assert arb(leg4["delta_sigma_lower"]) > 0
OUT["legacy_set"] = dict(
    m2_kept=leg2["kept"], m2_delta=str(leg2["delta_lower"]),
    m2_eta=str(leg2["eta"]), m4_kept=leg4["kept"],
    m4_delta_sigma=str(leg4["delta_sigma_lower"]))
print("LEGACY-SET CROSS-CHECK: delta =", leg2["delta_lower"],
      " delta_sigma =", leg4["delta_sigma_lower"])

# ---------------------------------------------------------------------------
# 7. geometry of the 7-disk subdivision
# ---------------------------------------------------------------------------
rng = np.random.default_rng(7)
mx = 0.0
centres = [(0.0, 0.0)] + [
    (math.sqrt(3) / 2 * math.cos(k * math.pi / 3),
     math.sqrt(3) / 2 * math.sin(k * math.pi / 3)) for k in range(6)]
for _ in range(200000):
    x, y = rng.uniform(-1, 1, 2)
    if x * x + y * y > 1:
        continue
    d = min(math.hypot(x - cx, y - cy) for cx, cy in centres)
    mx = max(mx, d)
OUT["subdivision_max_radius"] = mx
OUT["subdivision_covered"] = bool(mx <= 0.5 + 1e-12)
assert mx <= 0.5 + 1e-12
print("7-disk subdivision: max distance to a sub-centre =", mx,
      "<= 1/2  -- OK")

json.dump(OUT, open("arb_verify.json", "w"), indent=1)
print(json.dumps(OUT, indent=1))
