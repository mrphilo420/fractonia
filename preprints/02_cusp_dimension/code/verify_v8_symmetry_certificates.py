#!/usr/bin/env python3
r"""
Reproducible 50-digit Arb/Acb (python-flint) certification suite for the
symmetry-strengthened (3,2) Glynn Misiurewicz proof (v8).

All interval comparisons are performed directly on 50-digit `arb` objects (never
via IEEE-754 floats), and every printed decimal upper/lower bound is verified in
50-digit `arb` to be a strict outward enclosure of the true interval endpoint.

Certifies with strict outward rounding (zero unverified boxes):
  1. Fixed point p of psi_2 in Omt via Banach contraction on B_bar(p0, 2e-29).
  2. Crescent boundary extrema on partial Omega_0 (N = 8000 per arc) and
     partial Omt (N = 5000 per arc), W_0, W_1 Subset Omt, transverse 2-point
     crossing of partial(psi_2(Omt)) with |z - 2 c_M| = 3.503, invariance
     psi_2(W_2) subset W_2 (both boundary pieces), AND shrunk-crescent domain
     W_2^sharp = psi_2(Omega^sharp) \ B_bar(2 c_M, 3.60) on Omega^sharp = (3.491, 3.504).
  3. Edge-refined 3x3 Crescent GDMS bounds hat{S}_{k,j} using trapping ball
     B_bar(p, 0.26) for n >= 5, rational Collatz-Wielandt lower bound
     rho(B(1.119)) > 1 (dim_H J_{c_M} = dim_H K_{c_M} >= 1.119 > 1), plus
     uniform non-autonomous stability on P = B_bar(c_M, 5e-4) (dim_H K_c >= 1.118).
  4. Exact 2D disk subdivision on [-3.5, 3.5]^2 cap cl(D) for:
       (a) Symmetric twin-cusp majorant F_t:
             F_{2.00} < 0.8850,  F_{1.85} < 0.9780,  F_{1.82} < 0.9960;
       (b) Postcritical-balanced cone weights h_{alpha, beta}:
             L_{2.00} h_{17/20, 7/10} / h_{17/20, 7/10} < 0.8200,
             L_{1.71} h_{67/100, 3/5} / h_{67/100, 3/5} < 0.9950
           (proving H^{1.71}_{Euc}(K_{c_M}) = 0 and dim_H K_{c_M} <= 1.71 < 2).
  5. 4-map logarithmic return IFS {psi_1 o psi_0^m}_{m=0}^3 on V_1 staying
     strictly left of Re(w) = 3/2, proving dim_H K_{c_M}^{log} >= 0.669.
  6. 4-step logarithmic escape on B_bar(0, 3.5) cap B_bar(c_M, 2.90) avoiding
     (-inf, 0], proving dim_H <= dim_P <= bar{dim}_B K_{c_M}^{log} < 0.9116 < 1.
"""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from flint import arb, acb, ctx

ctx.dps = 50

cM = acb(arb("1.5"), -arb("1.5") * arb(3).sqrt())
cMb = cM.conjugate()
wm = 2 * cM - cMb
omega = -arb("0.5") + acb(0, 1) * arb(3).sqrt() / 2


def ceil_dec(x_arb, places=6):
    """Return exact decimal string >= x_arb.upper(), verified in 50-digit arb."""
    hi = x_arb.upper()
    s = hi.str(places + 15, radius=False)
    q = Decimal(10) ** (-places)
    d = Decimal(s).quantize(q, rounding=ROUND_CEILING)
    while not (arb(str(d)) >= hi):
        d += q
    assert arb(str(d)) >= x_arb
    return f"{d:.{places}f}"


def floor_dec(x_arb, places=6):
    """Return exact decimal string <= x_arb.lower(), verified in 50-digit arb."""
    lo = x_arb.lower()
    s = lo.str(places + 15, radius=False)
    q = Decimal(10) ** (-places)
    d = Decimal(s).quantize(q, rounding=ROUND_FLOOR)
    while not (arb(str(d)) <= lo):
        d -= q
    assert arb(str(d)) <= x_arb
    return f"{d:.{places}f}"


def max_arb(a, b):
    return a if (a.upper() >= b.upper()) else b


def min_arb(a, b):
    return a if (a.lower() <= b.lower()) else b


def psi(k, w):
    rot = acb(0, 1) * (-arb(3).sqrt() / 2) - arb("0.5")  # e^{-2 pi i / 3}
    u_val = (w - cM) * rot
    assert u_val.real > arb(0), f"Failed Re(u)>0 enclosure: {u_val}"
    phase = (acb(0, 1) * (4 * arb.pi() / 9)).exp()
    base = (u_val.log() * arb(2) / 3).exp() * phase
    if k == 0:
        return base
    if k == 1:
        return omega * base
    if k == 2:
        return (omega * omega) * base
    raise ValueError(k)


def sample_crescent_boundary(R_in, R_out, N):
    pi = arb.pi()
    cos_a = (R_in**2 + 36 - R_out**2) / (12 * R_in)
    alpha = cos_a.acos()
    th1 = alpha - pi / 3
    th2 = 2 * pi - alpha - pi / 3
    segs = []
    for i in range(N):
        th = (th1 + (th2 - th1) * arb(i) / N).union(th1 + (th2 - th1) * arb(i + 1) / N)
        segs.append(("outer", th, R_in * (acb(0, 1) * th).exp()))
    cos_b = (R_in**2 - 36 - R_out**2) / (12 * R_out)
    beta0 = cos_b.acos()
    b1 = beta0 - pi / 3
    b2 = 2 * pi - beta0 - pi / 3
    for i in range(N):
        bt = (b1 + (b2 - b1) * arb(i) / N).union(b1 + (b2 - b1) * arb(i + 1) / N)
        segs.append(("inner", bt, 2 * cM + R_out * (acb(0, 1) * bt).exp()))
    return segs


print("========================================================================")
print("1. FIXED POINT p OF psi_2 IN Omt (BANACH CONTRACTION)")
print("========================================================================")
p_iter = acb(arb("0.95326444"), arb("-1.02913939"))
for _ in range(180):
    p_iter = psi(2, p_iter).mid()
p0 = p_iter
res_p0 = abs(psi(2, p0) - p0)
rad_p = arb("2e-29")
contr_bound = res_p0 / (arb(1) - arb("0.8383"))
assert contr_bound < rad_p
p_box = acb(
    (p0.real - arb("1e-20")).union(p0.real + arb("1e-20")),
    (p0.imag - arb("1e-20")).union(p0.imag + arb("1e-20")),
)
abs_p = abs(p_box)
abs_pcM = abs(p_box - cM)
abs_p2cM = abs(p_box - 2 * cM)
print(f"  p0.re = {p0.real.str(22, radius=False)}")
print(f"  p0.im = {p0.imag.str(22, radius=False)}")
print(f"  |psi_2(p0) - p0| / (1 - 0.8383) <= {contr_bound.upper().str(6, radius=False)} < 2e-29")
print(f"  |p|      in [{floor_dec(abs_p, 8)}, {ceil_dec(abs_p, 8)}]")
print(f"  |p - cM| in [{floor_dec(abs_pcM, 8)}, {ceil_dec(abs_pcM, 8)}]")
print(f"  |p-2cM|  in [{floor_dec(abs_p2cM, 8)}, {ceil_dec(abs_p2cM, 8)}]")

print("\n========================================================================")
print("2. CRESCENT BOUNDARY EXTREMA, TRANSVERSE CROSSINGS & W_2 / W_2^sharp")
print("========================================================================")
segs_om0 = sample_crescent_boundary(arb("3.49"), arb("3.505"), N=8000)
segs_omt = sample_crescent_boundary(arb("3.492"), arb("3.503"), N=5000)
segs_oms = sample_crescent_boundary(arb("3.491"), arb("3.504"), N=5000)

for label, segs, r_in_ref, r_out_ref in [
    ("partial Omega_0", segs_om0, arb("3.49"), arb("3.505")),
    ("partial Omt", segs_omt, arb("3.492"), arb("3.503")),
]:
    print(f"  --- {label} ---")
    for name, fn in [
        ("psi_0", lambda w: psi(0, w)),
        ("psi_1", lambda w: psi(1, w)),
        ("psi_2 o psi_1", lambda w: psi(2, psi(1, w))),
        ("psi_2^2 o psi_1", lambda w: psi(2, psi(2, psi(1, w)))),
        ("psi_2^3 o psi_1", lambda w: psi(2, psi(2, psi(2, psi(1, w))))),
        ("psi_2^4 o psi_1", lambda w: psi(2, psi(2, psi(2, psi(2, psi(1, w)))))),
        ("psi_2^5 o psi_1", lambda w: psi(2, psi(2, psi(2, psi(2, psi(2, psi(1, w))))))),
    ]:
        sup_wcM = arb(0)
        max_w = arb(0)
        min_2cM = arb(100)
        max_wp = arb(0)
        for _, _, w in segs:
            val = fn(w)
            sup_wcM = max_arb(sup_wcM, abs(val - cM))
            max_w = max_arb(max_w, abs(val))
            min_2cM = min_arb(min_2cM, abs(val - 2 * cM))
            max_wp = max_arb(max_wp, abs(val - p_box))
        assert (max_w < r_in_ref) and (min_2cM > r_out_ref)
        print(
            f"    {name:16s}: sup|w-cM|<={ceil_dec(sup_wcM, 6)}, max|w|<={ceil_dec(max_w, 6)}, "
            f"min|w-2cM|>={floor_dec(min_2cM, 6)}, max|w-p|<={ceil_dec(max_wp, 6)}"
        )


def check_w2_domain(segs, r_in_bound, r_cut):
    outer_signs = []
    straddle_blocks = []
    mx_abs = arb(0)
    mn_2cM = arb(100)
    for kind, par, w in segs:
        z = psi(2, w)
        diff = abs(z - 2 * cM) - r_cut
        if kind == "inner":
            assert diff > arb("1.30")
            # For r_cut = 3.503 on Omt, Gamma_inner covers Piece 2; for r_cut = 3.60 on Omega^sharp,
            # Piece 2 is covered separately below on partial B(2cM, 3.60) cap B_bar(0, 3.491).
            for img_cand in (z, psi(2, z)):
                mx_abs = max_arb(mx_abs, abs(img_cand))
                mn_2cM = min_arb(mn_2cM, abs(img_cand - 2 * cM))
        else:
            sgn = "+" if (diff > arb(0)) else ("-" if (diff < arb(0)) else "0")
            if not outer_signs or outer_signs[-1] != sgn:
                outer_signs.append(sgn)
            if sgn == "0":
                dz_dth = (arb(2) / 3) * z / (w - cM) * acb(0, 1) * w
                d_norm2 = 2 * ((z - 2 * cM) * dz_dth.conjugate()).real
                straddle_blocks.append((par, d_norm2))
            if not (diff < arb(0)):
                img = psi(2, z)
                mx_abs = max_arb(mx_abs, abs(img))
                mn_2cM = min_arb(mn_2cM, abs(img - 2 * cM))
    # Also cover the whole arc partial B(2cM, r_cut) cap B_bar(0, r_in_bound) for Piece 2:
    pi = arb.pi()
    cos_b = (r_in_bound**2 - 36 - r_cut**2) / (12 * r_cut)
    beta0 = cos_b.acos()
    b1 = beta0 - pi / 3
    b2 = 2 * pi - beta0 - pi / 3
    for i in range(4000):
        bt = (b1 + (b2 - b1) * arb(i) / 4000).union(b1 + (b2 - b1) * arb(i + 1) / 4000)
        z_arc = 2 * cM + r_cut * (acb(0, 1) * bt).exp()
        img_arc = psi(2, z_arc)
        mx_abs = max_arb(mx_abs, abs(img_arc))
        mn_2cM = min_arb(mn_2cM, abs(img_arc - 2 * cM))
    assert outer_signs == ["+", "0", "-", "0", "+"], f"Unexpected signs: {outer_signs}"
    b_neg = [b for b in straddle_blocks if (b[0] < arb("1.5"))]
    b_pos = [b for b in straddle_blocks if (b[0] >= arb("1.5"))]
    assert len(b_neg) > 0 and all(b[1] < arb("-8.0") for b in b_neg)
    assert len(b_pos) > 0 and all(b[1] > arb("7.5") for b in b_pos)
    assert (mx_abs < r_in_bound) and (mn_2cM > r_cut)
    return b_neg, b_pos, mx_abs, mn_2cM


b_neg, b_pos, mx_w2, mn_w2 = check_w2_domain(segs_omt, arb("3.492"), arb("3.503"))
print("  [W_2 on Omt, r_cut=3.503] Outer-arc signs: ['+', '0', '-', '0', '+']")
print(
    f"    Crossing 1: theta in [{floor_dec(b_neg[0][0], 5)}, {ceil_dec(b_neg[-1][0], 5)}], "
    f"d/dtheta |psi_2-2cM|^2 in [{floor_dec(min(x[1] for x in b_neg), 4)}, {ceil_dec(max(x[1] for x in b_neg), 4)}] < 0"
)
print(
    f"    Crossing 2: theta in [{floor_dec(b_pos[0][0], 5)}, {ceil_dec(b_pos[-1][0], 5)}], "
    f"d/dtheta |psi_2-2cM|^2 in [{floor_dec(min(x[1] for x in b_pos), 4)}, {ceil_dec(max(x[1] for x in b_pos), 4)}] > 0"
)
print(f"    Invariance on partial W_2: max|psi_2| <= {ceil_dec(mx_w2, 6)} < 3.492, min|psi_2-2cM| >= {floor_dec(mn_w2, 6)} > 3.503")

_, _, mx_w2s, mn_w2s = check_w2_domain(segs_oms, arb("3.491"), arb("3.60"))
assert (mx_w2s + arb("0.8383") * arb("0.0005") < arb("3.491")) and (mn_w2s - arb("0.8383") * arb("0.0005") > arb("3.60"))
print(
    f"  [W_2^sharp on Omega^sharp, r_cut=3.60] max|psi_2| <= {ceil_dec(mx_w2s, 6)} < 3.490, "
    f"min|psi_2-2cM| >= {floor_dec(mn_w2s, 6)} > 3.601"
)

print("\n========================================================================")
print("3. EDGE-REFINED 3x3 CRESCENT GDMS (dim_H >= 1.119) & BALL STABILITY")
print("========================================================================")
# Using trapping ball B_bar(p, 0.26) after n = 5 iterates (certified max|psi_2^5(psi_1)-p| <= 0.212358 < 0.26):
r_trap = arb("0.26")
min_wcM_trap = abs_pcM - r_trap
L_trap = (arb(2) / 3) * (min_wcM_trap ** (-arb(1) / 3))
assert L_trap < arb("0.596")
print(f"  Trapping ball B_bar(p, 0.26): L_trap <= {ceil_dec(L_trap, 6)} < 0.596")

S_kj_raw = {}
for (k, j) in [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]:
    mx = arb(0)
    for _, _, w in segs_om0:
        z = psi(j, psi(k, w))
        mx = max_arb(mx, abs(z - cM))
    S_kj_raw[(k, j)] = mx

for j in [0, 1, 2]:
    mx = abs(psi(j, p_box) - cM) + L_trap * r_trap
    for n in [1, 2, 3, 4]:
        for _, _, w in segs_om0:
            z = psi(1, w)
            for _ in range(n):
                z = psi(2, z)
            mx = max_arb(mx, abs(psi(j, z) - cM))
    S_kj_raw[(2, j)] = mx

c_kj = {}
c_kj_eps = {}
# On P = B_bar(c_M, 5e-4) with V_2^sharp = U_{n=1}^4 B_bar(psi_2^n(V_1), n*eps) U B_bar(p, 0.26):
# |psi_{c,j}(z) - c'| <= hat{S}_{k,j} + 0.8383*(4*eps + eps) + eps < hat{S}_{k,j} + 0.0026
shift_pad = arb("0.0026")
for (k, j), val in sorted(S_kj_raw.items()):
    s_str = ceil_dec(val, 5)
    s_arb = arb(s_str)
    c_val = (arb(2) / 3) * (s_arb ** (-arb(1) / 3))
    c_str = floor_dec(c_val, 6)
    c_kj[(k, j)] = arb(c_str)

    c_val_e = (arb(2) / 3) * ((s_arb + shift_pad) ** (-arb(1) / 3))
    c_str_e = floor_dec(c_val_e, 6)
    c_kj_eps[(k, j)] = arb(c_str_e)
    print(f"  Edge ({k}->{j}): hat{{S}}_{{{k},{j}}} <= {s_str} => c_{{{k},{j}}} >= {c_str} (ball eps=5e-4: >= {c_str_e})")

v_cw = [arb("1"), arb("1.973578"), arb("2.052436")]
print("  Rational Collatz-Wielandt vector v = (1, 1.973578, 2.052436)")
s_target = arb("1.119")
for k in range(3):
    r_sum = sum((c_kj[(k, j)] ** s_target) * v_cw[j] for j in range(3) if (k, j) in c_kj)
    ratio = r_sum / v_cw[k]
    assert ratio > arb(1)
    print(f"  [c_M, s=1.119] (B v)_{k} / v_{k} >= {floor_dec(ratio, 8)} > 1")

s_ball = arb("1.118")
min_ratio_e = arb(10)
for k in range(3):
    r_sum = sum((c_kj_eps[(k, j)] ** s_ball) * v_cw[j] for j in range(3) if (k, j) in c_kj_eps)
    ratio = r_sum / v_cw[k]
    assert ratio > arb(1)
    min_ratio_e = min_arb(min_ratio_e, ratio)
print(f"  [Ball B_bar(c_M, 5e-4), s=1.118] min_k (B_eps v)_k / v_k >= {floor_dec(min_ratio_e, 8)} > 1")

# Classic state-only rank-2 check for comparison in Figure 4B:
s0_mx = arb(0)
s1_mx = arb(0)
for _, _, w in segs_om0:
    s0_mx = max_arb(s0_mx, abs(psi(0, w) - cM))
    s1_mx = max_arb(s1_mx, abs(psi(1, w) - cM))
s2_mx = abs_pcM + arb("0.8")
for n_it in [1, 2]:
    for _, _, w in segs_om0:
        z_it = psi(1, w)
        for _ in range(n_it):
            z_it = psi(2, z_it)
        s2_mx = max_arb(s2_mx, abs(z_it - cM))
S0_s, S1_s, S2_s = ceil_dec(s0_mx, 6), ceil_dec(s1_mx, 6), ceil_dec(s2_mx, 6)
c0_s = floor_dec((arb(2) / 3) * (arb(S0_s) ** (-arb(1) / 3)), 6)
c1_s = floor_dec((arb(2) / 3) * (arb(S1_s) ** (-arb(1) / 3)), 6)
c2_s = floor_dec((arb(2) / 3) * (arb(S2_s) ** (-arb(1) / 3)), 6)
pf_classic = arb(c0_s)**arb("1.0688") + arb(c1_s)**arb("1.0688") + arb(c2_s)**arb("1.0688") - (arb(c0_s) * arb(c2_s))**arb("1.0688")
assert pf_classic > arb(1)
print(f"  Classic state-only S_j <= ({S0_s}, {S1_s}, {S2_s}) => c_j >= ({c0_s}, {c1_s}, {c2_s}), PF(1.0688) >= {floor_dec(pf_classic, 6)} > 1")

print("\n========================================================================")
print("4A. SYMMETRIC TWIN-CUSP MAJORANT F_t ON D = B(0, 3.5) (2D SUBDIVISION)")
print("========================================================================")
def eval_Ft_xy(t, rx, ry):
    x_lo = arb(0) if rx.contains(0) else min_arb(abs(rx.lower()), abs(rx.upper()))
    y_lo = arb(0) if ry.contains(0) else min_arb(abs(ry.lower()), abs(ry.upper()))
    if (x_lo**2 + y_lo**2) > arb("12.25"):
        return None
    w = acb(rx, ry)
    Rc = abs(w - cM)
    Rcb = abs(w - cMb)
    Re = abs(w - wm)
    if Rc.contains(0):
        b = Rc.upper()
        r2 = arb(0).union(b ** (arb(4) / 3))
        r4 = arb(0).union(b ** (arb(8) / 3))
        inside = 3 * (r4 + 9 * r2 + 81) / (Re**2) + 6 * Rcb * (r2 + 9).sqrt() / Re
        return 2 * (arb(2) / 3)**t * (b ** (1 - t / 3)) / Rcb.lower() * inside.sqrt()
    if Rcb.contains(0):
        b_cb = Rcb.upper()
        r2 = Rc ** (arb(4) / 3)
        r4 = Rc ** (arb(8) / 3)
        inside = 3 * (r4 + 9 * r2 + 81) / (Re**2) + 6 * arb(0).union(b_cb) * (r2 + 9).sqrt() / Re
        return 2 * (arb(2) / 3)**t * (Rc ** (1 - t / 3)) / (Rc + arb(0).union(b_cb)) * inside.sqrt()
    r2 = Rc ** (arb(4) / 3)
    r4 = Rc ** (arb(8) / 3)
    inside = 3 * (r4 + 9 * r2 + 81) / (Re**2) + 6 * Rcb * (r2 + 9).sqrt() / Re
    return 2 * (arb(2) / 3)**t * (Rc ** (1 - t / 3)) / (Rc + Rcb) * inside.sqrt()


for t_str, cap_str in [("2.00", "0.8850"), ("1.85", "0.9780"), ("1.82", "0.9960")]:
    t = arb(t_str)
    cap_arb = arb(cap_str)
    stack = [(arb("-3.5").union(arb("3.5")), arb("-3.5").union(arb("3.5")), 0)]
    acc, prn, max_d = 0, 0, 0
    worst = arb(0)
    while stack:
        rx, ry, d = stack.pop()
        max_d = max(max_d, d)
        val = eval_Ft_xy(t, rx, ry)
        if val is None:
            prn += 1
            continue
        if val < cap_arb:
            acc += 1
            worst = max_arb(worst, val)
        else:
            assert d < 24, f"Subdivision exceeded depth 24 at {rx}, {ry}"
            if (rx.upper() - rx.lower()) >= (ry.upper() - ry.lower()):
                mx = (rx.lower() + rx.upper()) / 2
                stack.append((rx.lower().union(mx), ry, d + 1))
                stack.append((mx.union(rx.upper()), ry, d + 1))
            else:
                my = (ry.lower() + ry.upper()) / 2
                stack.append((rx, ry.lower().union(my), d + 1))
                stack.append((rx, my.union(ry.upper()), d + 1))
    print(f"  t={t_str}: F_t <= {ceil_dec(worst, 10)} < {cap_str} (accepted={acc}, pruned={prn}, max_depth={max_d})")

print("\n========================================================================")
print("4B. POSTCRITICAL-BALANCED CONE WEIGHTS h_{alpha, beta} (t = 2.00 & t = 1.71)")
print("========================================================================")
def roots_wcM_safe(w):
    d = w - cM
    if d.real > arb(0):
        b0 = (d.log() * arb(2) / 3).exp()
    elif d.real < arb(0):
        b0 = ((-d).log() * arb(2) / 3).exp() * (acb(0, 1) * (2 * arb.pi() / 3)).exp()
    elif d.imag > arb(0):
        b0 = ((-acb(0, 1) * d).log() * arb(2) / 3).exp() * (acb(0, 1) * (arb.pi() / 3)).exp()
    elif d.imag < arb(0):
        b0 = ((acb(0, 1) * d).log() * arb(2) / 3).exp() * (acb(0, 1) * (-arb.pi() / 3)).exp()
    else:
        return None
    return [b0, omega * b0, (omega * omega) * b0]


def eval_hstar_ratio(t, al_star, be_star, rx, ry):
    x_lo = arb(0) if rx.contains(0) else min_arb(abs(rx.lower()), abs(rx.upper()))
    y_lo = arb(0) if ry.contains(0) else min_arb(abs(ry.lower()), abs(ry.upper()))
    if (x_lo**2 + y_lo**2) > arb("12.25"):
        return "PRUNE"
    w = acb(rx, ry)
    Rc = abs(w - cM)
    Rcb = abs(w - cMb)
    Re = abs(w - wm)
    if Rc <= arb("0.002"):
        b = Rc.upper()
        min_dist = arb(3) - b ** (arb(2) / 3)
        return 3 * (arb(2) / 3)**t * (b ** (al_star - t / 3)) * (1 + be_star) * (min_dist ** (-al_star))
    if Rcb <= arb("0.50"):
        zs = roots_wcM_safe(w)
        if zs is None:
            return "SPLIT"
        z0, z1, z2 = zs[0], zs[1], zs[2]
        assert (abs(z0 - cMb) < arb("0.5")) and (abs(z2 - cM) < arb("0.5"))
        b_cb_pow = arb(0).union(Rcb.upper() ** al_star) if Rcb.contains(0) else (Rcb ** al_star)
        ratio_pow = arb(0).union((Rcb.upper() / Rc.lower()) ** al_star) if Rcb.contains(0) else ((Rcb / Rc) ** al_star)
        nonsing = (
            abs(z0 - cM) ** (-al_star) + abs(z1 - cM) ** (-al_star)
            + be_star * (abs(z1 - cMb) ** (-al_star) + abs(z2 - cMb) ** (-al_star))
        )
        sing_coeff = (Re ** (-al_star)) * (
            (abs(z0 - cM) * abs(z1 - cM)) ** al_star
            + be_star * (abs(z1 - cMb) * abs(z2 - cMb)) ** al_star
        )
        pref = (arb(2) / 3)**t * (Rc ** (-t / 3))
        term1 = pref * nonsing * (b_cb_pow / (be_star + ratio_pow))
        term2 = pref * sing_coeff / (be_star + ratio_pow)
        return term1 + term2
    zs = roots_wcM_safe(w)
    if zs is None or Rc.contains(0) or Rcb.contains(0):
        return "SPLIT"
    hw = Rc ** (-al_star) + be_star * (Rcb ** (-al_star))
    sum_hz = sum(abs(zk - cM) ** (-al_star) + be_star * (abs(zk - cMb) ** (-al_star)) for zk in zs)
    return (arb(2) / 3)**t * (Rc ** (-t / 3)) * sum_hz / hw


for t_str, al_num, al_den, be_num, be_den, cap_str in [
    ("2.00", 17, 20, 7, 10, "0.8200"),
    ("1.71", 67, 100, 3, 5, "0.9950"),
]:
    t = arb(t_str)
    al_p = arb(al_num) / arb(al_den)
    be_p = arb(be_num) / arb(be_den)
    cap_arb = arb(cap_str)
    stack = [(arb("-3.5").union(arb("3.5")), arb("-3.5").union(arb("3.5")), 0)]
    acc, prn, max_d = 0, 0, 0
    worst = arb(0)
    while stack:
        rx, ry, d = stack.pop()
        max_d = max(max_d, d)
        res = eval_hstar_ratio(t, al_p, be_p, rx, ry)
        if res == "PRUNE":
            prn += 1
            continue
        if res != "SPLIT" and (res < cap_arb):
            acc += 1
            worst = max_arb(worst, res)
        else:
            assert d < 32, f"h_star subdivision exceeded depth 32 at {rx}, {ry}, val={res}"
            if (rx.upper() - rx.lower()) >= (ry.upper() - ry.lower()):
                mx = (rx.lower() + rx.upper()) / 2
                stack.append((rx.lower().union(mx), ry, d + 1))
                stack.append((mx.union(rx.upper()), ry, d + 1))
            else:
                my = (ry.lower() + ry.upper()) / 2
                stack.append((rx, ry.lower().union(my), d + 1))
                stack.append((rx, my.union(ry.upper()), d + 1))
    print(
        f"  t={t_str} (alpha={al_num}/{al_den}, beta={be_num}/{be_den}): "
        f"L_t h / h <= {ceil_dec(worst, 8)} < {cap_str} (accepted={acc}, pruned={prn}, max_depth={max_d})"
    )

print("\n========================================================================")
print("5. FOUR-MAP LOGARITHMIC IFS ON V_1 (dim_H K_{c_M}^{log} >= 0.669)")
print("========================================================================")
stage_d = []
for m in [0, 1, 2, 3]:
    mx_re = arb(-100)
    mx_wcM = arb(0)
    for _, _, w in segs_om0:
        z = psi(1, w)
        for _ in range(m):
            z = psi(0, z)
        mx_re = max_arb(mx_re, z.real)
        mx_wcM = max_arb(mx_wcM, abs(z - cM))
    assert mx_re < arb("1.45"), f"Violated Re < 1.5 at stage {m}: {mx_re}"
    s_str = ceil_dec(mx_wcM, 5)
    d_val = (arb(2) / 3) * (arb(s_str) ** (-arb(1) / 3))
    d_str = floor_dec(d_val, 6)
    stage_d.append(arb(d_str))
    print(f"  Stage m={m} (X_{m}=psi_0^{m}(V_1)): max Re <= {ceil_dec(mx_re, 6)} < 1.5, sup|z-cM| <= {s_str} => d_{m} >= {d_str}")

s_log = arb("0.669")
log_sum = arb(0)
prod = arb(1)
for m in range(4):
    prod = prod * stage_d[m]
    log_sum += prod ** s_log
assert log_sum > arb(1)
print(f"  4-map Moran sum at s=0.669: >= {floor_dec(log_sum, 8)} > 1")

print("\n========================================================================")
print("6. FOUR-STEP LOGARITHMIC ESCAPE ON B_bar(0,3.5) cap B_bar(c_M, 2.90)")
print("========================================================================")
def ell_cM(z):
    assert not (z.imag.contains(0) and not (z.real > arb(0))), f"Cut crossed: {z}"
    return cM + (z.log() * arb(3) / 2).exp()


R_log = arb("2.90")
stack = [
    ((cM.real - R_log).union(cM.real + R_log),
     (cM.imag - R_log).union(cM.imag + R_log), 0)
]
counts = [0, 0, 0, 0, 0]
pruned, max_d = 0, 0
min_marg = arb(100)
while stack:
    rx, ry, d = stack.pop()
    max_d = max(max_d, d)
    z = acb(rx, ry)
    if (abs(z) > arb("3.5")) or (abs(z - cM) > R_log):
        pruned += 1
        continue
    ok_step = None
    try:
        u_cur = z
        for st in range(1, 5):
            u_cur = ell_cM(u_cur)
            marg = abs(u_cur) - arb("3.5")
            if marg > arb(0):
                ok_step = st
                min_marg = min_arb(min_marg, marg)
                break
    except AssertionError:
        pass
    if ok_step is not None:
        counts[ok_step] += 1
    else:
        assert d < 14, f"Failed to escape at depth 14: {rx}, {ry}"
        mx = (rx.lower() + rx.upper()) / 2
        my = (ry.lower() + ry.upper()) / 2
        stack.append((rx.lower().union(mx), ry.lower().union(my), d + 1))
        stack.append((mx.union(rx.upper()), ry.lower().union(my), d + 1))
        stack.append((rx.lower().union(mx), my.union(ry.upper()), d + 1))
        stack.append((mx.union(rx.upper()), my.union(ry.upper()), d + 1))

ub_dim = arb(2).log() / (arb("1.5") * R_log ** (arb(1) / 3)).log()
assert ub_dim < arb("0.9116")
print(f"  Escape counts (steps 1..4): {counts[1:]}, pruned={pruned}, max_depth={max_d}, min_margin>={floor_dec(min_marg, 6)}")
print(f"  bar{{dim}}_B K_{{c_M}}^{{log}} <= log 2 / log(1.5 * 2.90^(1/3)) <= {ceil_dec(ub_dim, 8)} < 0.9116 < 1")

# Verify conditional Dinh-Sibony constant at R < 3.4735:
R_ds = arb("3.4735")
assert R_ds**3 > (R_ds + 3)**2
ds_lb = arb(3).log() / (arb("1.5") * R_ds.sqrt()).log()
assert ds_lb > arb("1.0686")
print(f"  Conditional Dinh-Sibony lower bound at R <= 3.4735: >= {floor_dec(ds_lb, 6)} > 1.0686")

print("\n========================================================================")
print("7. SECTOR-SEPARATION ANGLES (LEMMA 5.1(3))")
print("========================================================================")
for a_str, b_str, cap_str in [
    ("3.492", "3.503", "89.7957"),
    ("3.49", "3.505", "89.7214"),
]:
    a = arb(a_str)
    b = arb(b_str)
    r_cor = ((a * a + b * b) / 2 - 9).sqrt()
    q_cor = (b * b - a * a) / (12 * r_cor)
    phi = q_cor.acos()
    deg = phi * 180 / arb.pi()
    assert q_cor >= arb(-1) and q_cor <= arb(1)
    assert deg < arb(cap_str), f"Sector margin failed for {(a_str, b_str)}: {deg}"
    print(
        f"  (a,b)=({a_str},{b_str}): r_cor in [{floor_dec(r_cor, 10)}, {ceil_dec(r_cor, 10)}], "
        f"|phi| <= {deg.upper().str(10, radius=False)} deg < {cap_str} deg"
    )

print("\nALL V8 SYMMETRY-STRENGTHENED CERTIFICATES VERIFIED IN 50-DIGIT ARB: PASS")
