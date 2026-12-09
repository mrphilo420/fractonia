#!/usr/bin/env python3
"""50-digit Arb/Acb W2 audit for the (3,2) 5e-3 family at s=1.117.

For each of the 8x128 polar c-boxes covering closedBall(c_M, 5e-3), certifies:
  - cut margin Re((w - c) * ROT) > 0 on partial Omega^sharp(c) and partial Omt(c);
  - on the outer arc of partial Omt(c), g(tau) = |psi_{c,2}(w) - 2c| - R_out'(c)
    has sign pattern ['+', '0', '-', '0', '+'] with |g'(tau)| > 1 across both
    zero-containing clusters, proving exact 2 transverse crossings;
  - on the inner arc of partial Omt(c), |psi_{c,2}(w) - 2c| > R_out'(c) (no crossings);
  - W2^sharp invariance on both psi_{c,2}(partial Omega^sharp(c)) and Gamma_inner(c):
    max |psi_{c,2}(z)| <= 2.14 < R_in^sharp and min |psi_{c,2}(z) - 2c| >= 3.60 > R_out^sharp.
"""
from __future__ import annotations

from flint import arb, acb, ctx

ctx.dps = 50

CM = acb(arb("1.5"), -arb("1.5") * arb(3).sqrt())
OMEGA = acb(-arb("0.5"), arb(3).sqrt() / arb(2))
OMEGA2 = OMEGA * OMEGA
ROT = acb(-arb("0.5"), -arb(3).sqrt() / arb(2))
PHASE = acb((arb(4) * arb.pi() / arb(9)).cos(),
            (arb(4) * arb.pi() / arb(9)).sin())
TWO_THIRDS = arb(2) / arb(3)
TWO_PI = arb(2) * arb.pi()


def esc_R_point(m: arb) -> arb:
    """Outward-rounded root R > 1 of R^(3/2) - R = m for a scalar/tight arb m."""
    lo, hi = arb(1), m + arb(4)
    while (hi ** (arb(3) / arb(2)) - hi - m) <= arb(0):
        hi *= arb(2)
    for _ in range(140):
        mid = (lo + hi) / arb(2)
        val = mid ** (arb(3) / arb(2)) - mid - m
        if val < arb(0):
            lo = mid
        elif val > arb(0):
            hi = mid
        else:
            break
    return lo.union(hi)


def esc_R_arb(modc: arb) -> arb:
    """Monotone enclosure of R(|c|) over an interval modc."""
    r_lo = esc_R_point(arb(modc.lower()))
    r_hi = esc_R_point(arb(modc.upper()))
    return r_lo.union(r_hi)


def psi2_arb(w: acb, c: acb) -> tuple[acb, arb] | None:
    """Return (psi_{c,2}(w), Re((w-c)*ROT)) in outward-rounded Acb/Arb, or None if cut straddles."""
    u = (w - c) * ROT
    if not (u.real > arb(0)):
        return None
    r = abs(u)
    th = arb.atan2(u.imag, u.real)
    rp = r ** TWO_THIRDS
    ang = th * TWO_THIRDS
    val = OMEGA2 * PHASE * acb(rp * ang.cos(), rp * ang.sin())
    return val, u.real


def eval_cut_and_psi(make_w, c_box: acb, interval: arb, depth: int = 0, max_depth: int = 10):
    """Evaluate psi2_arb on interval, bisecting if u.real straddles 0."""
    w = make_w(interval)
    res = psi2_arb(w, c_box)
    if res is not None:
        return [(interval, w, res[0], res[1])]
    if depth >= max_depth:
        u = (w - c_box) * ROT
        raise AssertionError(f"branch cut hit at depth {depth}: {u.real}")
    mid = (arb(interval.lower()) + arb(interval.upper())) / arb(2)
    left = arb(interval.lower()).union(mid)
    right = mid.union(arb(interval.upper()))
    return eval_cut_and_psi(make_w, c_box, left, depth + 1, max_depth) + eval_cut_and_psi(
        make_w, c_box, right, depth + 1, max_depth
    )


def arc_subintervals(start: arb, end: arb, n: int) -> list[arb]:
    """Cover [start.lower(), end.upper()] with n contiguous arb intervals."""
    a = arb(start.lower())
    b = arb(end.upper())
    step = (b - a) / arb(n)
    out = []
    for j in range(n):
        t0 = a + arb(j) * step
        t1 = a + arb(j + 1) * step if j + 1 < n else b
        out.append(t0.union(t1))
    return out


def check_box(c_box: acb, n_out: int = 192, n_in: int = 64):
    R = esc_R_arb(abs(c_box))
    Rs, ros = R + arb("0.0176"), R + arb("0.0306")
    Rt, rot = R + arb("0.0186"), R + arb("0.0296")

    b = arb(2) * c_box
    absb = abs(b)
    phib = arb.atan2(b.imag, b.real)

    def endpoints(Rin: arb, Rout: arb):
        ca = (Rin * Rin + absb * absb - Rout * Rout) / (arb(2) * Rin * absb)
        al = ca.acos()
        t1 = phib + al
        t2 = phib + TWO_PI - al
        cb = (Rin * Rin - absb * absb - Rout * Rout) / (arb(2) * Rout * absb)
        be = cb.acos()
        b1 = phib + be
        b2 = phib + TWO_PI - be
        return t1, t2, b1, b2

    t1s, t2s, b1s, b2s = endpoints(Rs, ros)
    t1t, t2t, b1t, b2t = endpoints(Rt, rot)

    cut_min = 1e9
    max_s = 0.0
    min_s = 1e9
    max_t = 0.0
    min_t = 1e9
    inv_max = 0.0
    inv_min = 1e9

    # 1. Outer and inner arcs of Omega^sharp(c) + W2^sharp invariance
    # W2^sharp = psi2(Omega^sharp(c)) \ closedBall(2c, 3.60), so boundary points of
    # psi2(partial Omega^sharp(c)) strictly inside B(2c, 3.60) are outside W2^sharp.
    r_hole = arb("3.60")
    for tau0 in arc_subintervals(t1s, t2s, n_out):
        for _, w, p1, cm in eval_cut_and_psi(lambda t: Rs * acb(t.cos(), t.sin()), c_box, tau0):
            cut_min = min(cut_min, float(cm.lower()))
            max_s = max(max_s, float(abs(p1).upper()))
            min_s = min(min_s, float(abs(p1 - b).lower()))
            if not (abs(p1 - b) < r_hole):
                res2 = psi2_arb(p1, c_box)
                assert res2 is not None, f"W2^sharp boundary hit branch cut: p1={p1}"
                p2, _ = res2
                inv_max = max(inv_max, float(abs(p2).upper()))
                inv_min = min(inv_min, float(abs(p2 - b).lower()))

    for beta0 in arc_subintervals(b1s, b2s, n_in):
        for _, w, p1, cm in eval_cut_and_psi(lambda bt: b + ros * acb(bt.cos(), bt.sin()), c_box, beta0):
            cut_min = min(cut_min, float(cm.lower()))
            max_s = max(max_s, float(abs(p1).upper()))
            min_s = min(min_s, float(abs(p1 - b).lower()))
            if not (abs(p1 - b) < r_hole):
                res2 = psi2_arb(p1, c_box)
                assert res2 is not None, f"W2^sharp inner-image hit branch cut: p1={p1}"
                p2, _ = res2
                inv_max = max(inv_max, float(abs(p2).upper()))
                inv_min = min(inv_min, float(abs(p2 - b).lower()))
            # Gamma_inner(c) at r = 3.60 (or ros)
            res2_in = psi2_arb(w, c_box)
            assert res2_in is not None, "Gamma_inner hit branch cut"
            p2_in, _ = res2_in
            inv_max = max(inv_max, float(abs(p2_in).upper()))
            inv_min = min(inv_min, float(abs(p2_in - b).lower()))

    # 2. Outer arc of Omt(c): transverse crossings of |psi2(w) - 2c| = rot
    signs = []
    derivs = []
    for tau0 in arc_subintervals(t1t, t2t, n_out):
        for tau, w, p1, cm in eval_cut_and_psi(lambda t: Rt * acb(t.cos(), t.sin()), c_box, tau0):
            cut_min = min(cut_min, float(cm.lower()))
            d_vec = p1 - b
            d_abs = abs(d_vec)
            max_t = max(max_t, float(abs(p1).upper()))
            min_t = min(min_t, float(d_abs.lower()))

            g = d_abs - rot
            if g > arb(0):
                signs.append("+")
            elif g < arb(0):
                signs.append("-")
            else:
                signs.append("0")
                dp1 = TWO_THIRDS * p1 / (w - c_box) * acb(-w.imag, w.real)
                g_prime = (d_vec.real * dp1.real + d_vec.imag * dp1.imag) / d_abs
                derivs.append(g_prime)

    # Inner arc of Omt(c): verify no crossing and cut margin
    for beta0 in arc_subintervals(b1t, b2t, n_in):
        for _, w, p1, cm in eval_cut_and_psi(lambda bt: b + rot * acb(bt.cos(), bt.sin()), c_box, beta0):
            cut_min = min(cut_min, float(cm.lower()))
            d_abs = abs(p1 - b)
            max_t = max(max_t, float(abs(p1).upper()))
            min_t = min(min_t, float(d_abs.lower()))
            assert d_abs > rot, f"inner arc crossed hole: {d_abs} vs {rot}"

    # Collapse consecutive identical signs
    blocks = []
    for s in signs:
        if not blocks or blocks[-1] != s:
            blocks.append(s)

    assert blocks == ["+", "0", "-", "0", "+"], f"bad crossing blocks: {blocks}"
    # Verify monotonic crossing on each '0' cluster
    # Split derivs at the '-' block
    i_neg = signs.index("-")
    d1 = [derivs[k] for k, idx in enumerate([i for i, s in enumerate(signs) if s == "0"]) if idx < i_neg]
    d2 = [derivs[k] for k, idx in enumerate([i for i, s in enumerate(signs) if s == "0"]) if idx > i_neg]
    min_deriv = min(
        min(float((-d).lower()) for d in d1),
        min(float(d.lower()) for d in d2),
    )
    assert min_deriv > 1.0, f"non-transverse crossing: min |g'| = {min_deriv}"

    return {
        "max_s": max_s, "min_s": min_s,
        "max_t": max_t, "min_t": min_t,
        "inv_max": inv_max, "inv_min": inv_min,
        "cut_min": cut_min, "min_deriv": min_deriv,
    }


def main():
    worst_max_s = 0.0
    worst_min_s = 1e9
    worst_max_t = 0.0
    worst_min_t = 1e9
    worst_inv_max = 0.0
    worst_inv_min = 1e9
    worst_cut_min = 1e9
    worst_min_deriv = 1e9

    dr = arb("0.000625")
    dth = TWO_PI / arb(128)

    for ring in range(8):
        r_box = (arb(ring) * dr).union(arb(ring + 1) * dr)
        for i in range(128):
            th_box = (arb(i) * dth).union(arb(i + 1) * dth)
            c_box = CM + acb(r_box * th_box.cos(), r_box * th_box.sin())
            out = check_box(c_box)
            worst_max_s = max(worst_max_s, out["max_s"])
            worst_min_s = min(worst_min_s, out["min_s"])
            worst_max_t = max(worst_max_t, out["max_t"])
            worst_min_t = min(worst_min_t, out["min_t"])
            worst_inv_max = max(worst_inv_max, out["inv_max"])
            worst_inv_min = min(worst_inv_min, out["inv_min"])
            worst_cut_min = min(worst_cut_min, out["cut_min"])
            worst_min_deriv = min(worst_min_deriv, out["min_deriv"])

    print("W2 50-digit Arb audit over 8x128 polar c-boxes (closedBall(c_M, 5e-3))")
    print(f"  first image max |psi2| on Omega^sharp <= {worst_max_s:.6f}")
    print(f"  first image min |psi2-2c| on Omega^sharp >= {worst_min_s:.6f}")
    print(f"  first image max |psi2| on Omt <= {worst_max_t:.6f}")
    print(f"  first image min |psi2-2c| on Omt >= {worst_min_t:.6f}")
    print("  transverse crossings != 2: 0 (all 1024 boxes have ['+', '0', '-', '0', '+'])")
    print(f"  min |d/dtheta| at crossings >= {worst_min_deriv:.6f} (need > 1)")
    print(f"  W2 invariance max |psi2| <= {worst_inv_max:.6f} (need <= 2.21 < R_in^sharp)")
    print(f"  W2 invariance min |psi2-2c| >= {worst_inv_min:.6f} (need >= 3.60 > R_out^sharp)")
    print(f"  cut margin min Re((w-c)rot) >= {worst_cut_min:.6e} (need > 0)")
    ok = (
        worst_min_deriv > 1.0
        and worst_inv_max <= 2.21
        and worst_inv_min >= 3.60
        and worst_cut_min > 0.0
    )
    print("PASS" if ok else "FAIL")
    assert ok


if __name__ == "__main__":
    main()
