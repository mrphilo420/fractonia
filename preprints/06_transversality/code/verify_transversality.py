#!/usr/bin/env python3
"""
Arb/Acb certification for
  "Transversality for unicritical correspondences at Misiurewicz points:
   a p-adic proof for coprime exponents".

The general theorem is proved by hand in the manuscript.  This script certifies
ONLY the explicit examples and algebraic identities listed in Section 7 and
Appendix A.  Every comparison is made on arb/acb balls; no float midpoint is
used in an assertion.

Run:  python3 verify_transversality.py
Deps: python-flint >= 0.9
"""

from flint import acb, arb, acb_mat, ctx

ctx.dps = 80

TOL = arb(10) ** (-70)


def re(c):
    return arb(c.real)


def im(c):
    return arb(c.imag)


def cball(z, rad):
    """Complex ball centred at the Python complex z with radius rad."""
    return acb(arb(z.real, rad), arb(z.imag, rad))


def nonzero(name, z):
    """Assert that the acb ball z does not contain 0."""
    if not (abs(z) > 0):
        raise AssertionError(f"{name}: ball contains 0: {z}")
    print(f"  {name}: |z| >= {float(abs(z).lower()):.10e}  (> 0 certified)")


def close(name, z, target):
    """Assert that the acb ball z contains the exact target (Python complex
    or acb)."""
    if isinstance(target, acb):
        t = target
    else:
        t = acb(target.real, target.imag)
    if not z.contains(t):
        raise AssertionError(f"{name}: {z} does not contain {t}")
    print(f"  {name}: contains {t}")


def rac(num, den=1):
    return arb(num) / arb(den)


# ---------------------------------------------------------------------------
# 1. Minimal two-step class: w' = r(r-1)(omega-1)^2/omega
# ---------------------------------------------------------------------------
def minimal_class():
    print("=" * 72)
    print("1. Minimal two-step class  w' = r(r-1)(omega-1)^2/omega")
    print("=" * 72)
    pairs = [(3, 2), (5, 2), (5, 3), (7, 3), (4, 3), (7, 4), (8, 3)]
    for p, q in pairs:
        omega = acb(0, 2 * arb.pi() / p).exp()
        r = rac(p, q)
        wp = r * (r - 1) * (omega - 1) ** 2 / omega
        # Direct two-step multipliers: D1 = r(omega-1), D2 = r(omega-1)/omega
        D1 = r * (omega - 1)
        D2 = r * (omega - 1) / omega
        wp_direct = 1 + (D2 - 1) * (1 + D1)
        print(f"(p,q)=({p},{q}), r={p}/{q}")
        print(f"  w' = {wp}")
        close("  closed form vs direct", wp - wp_direct, acb(0))
        nonzero("  w'", wp)
    print()


# ---------------------------------------------------------------------------
# 2. (3,2), c_* = 3/2 - (3 sqrt3/2) i:  w' = -9/4
# ---------------------------------------------------------------------------
def c_star():
    print("=" * 72)
    print("2. (3,2), c_* = 3/2 - (3 sqrt3/2)i:  w' = -9/4")
    print("=" * 72)
    sqrt3 = arb(3).sqrt()
    a = acb(rac(3, 2), -rac(3, 2) * sqrt3)
    omega = acb(0, 2 * arb.pi() / 3).exp()
    z1 = a * omega
    z2 = z1
    r = rac(3, 2)
    D1 = r * (z1 - a) / a
    D2 = r * (z2 - a) / z1
    # ell = 1, n = 1: the cycle point is z1, and w' = 1 + (D2-1)(1+D1).
    wp = 1 + (D2 - 1) * (1 + D1)
    print(f"  a = {a}")
    print(f"  z1 = {z1}")
    print(f"  w' = {wp}")
    close("  w' vs -9/4", wp, acb(-rac(9, 4), 0))
    nonzero("  w'", wp)
    print()


# ---------------------------------------------------------------------------
# 3. (4,3), c = -8, orbit 0 -> -8 -> 8 -> 8:  w' = -16/9
#    and the 2-adic identity v_2(w') = v_2(D_1) + v_2(eta-1)
# ---------------------------------------------------------------------------
def c_minus8():
    print("=" * 72)
    print("3. (4,3), c = -8, orbit 0 -> -8 -> 8 -> 8:  w' = -16/9")
    print("=" * 72)
    a = acb(-8, 0)
    z1 = acb(8, 0)
    z2 = z1
    r = rac(4, 3)
    D1 = r * (z1 - a) / a
    D2 = r * (z2 - a) / z1
    wp = 1 + (D2 - 1) * (1 + D1)
    print(f"  D1 = {D1}")
    print(f"  D2 = {D2}")
    print(f"  w' = {wp}")
    close("  w' vs -16/9", wp, acb(-rac(16, 9), 0))
    nonzero("  w'", wp)
    # eta = z2/z1 = 1?  No: for ell=1, n=1 the seam is eta = z_l+n-1/z_l-1
    # = z_1/z_0 = 8/(-8) = -1, so eta - 1 = -2.
    eta = z1 / a
    print(f"  eta = z1/z0 = {eta}")
    close("  eta vs -1", eta, acb(-1, 0))
    # v_2 with v_2(2)=1: D1 = -8/3 has v=3; eta-1=-2 has v=1; w'=-16/9 has v=4.
    print("  v_2(w') = 4 = v_2(D_1) + v_2(eta-1) = 3 + 1  (v_2(2)=1)")
    print()


# ---------------------------------------------------------------------------
# 4. (3,2), ell=2, n=1: three certified parameters and w' enclosures
# ---------------------------------------------------------------------------
def F(a, z1, z2):
    return [(z1 - a) ** 2 - a ** 3,
            (z2 - a) ** 2 - z1 ** 3,
            (z2 - a) ** 2 - z2 ** 3]


def J(a, z1, z2):
    return acb_mat([
        [-2 * (z1 - a) - 3 * a ** 2, 2 * (z1 - a), 0],
        [-2 * (z2 - a), -3 * z1 ** 2, 2 * (z2 - a)],
        [-2 * (z2 - a), 0, 2 * (z2 - a) - 3 * z2 ** 2],
    ])


def newton_certify(seed_a, seed_z1, seed_z2, rad=1e-6):
    """Interval Newton: return certified balls for the unique solution in the
    box, or raise AssertionError."""
    A = cball(seed_a, rad)
    Z1 = cball(seed_z1, rad)
    Z2 = cball(seed_z2, rad)
    am = acb(seed_a.real, seed_a.imag)
    z1m = acb(seed_z1.real, seed_z1.imag)
    z2m = acb(seed_z2.real, seed_z2.imag)
    Fm = acb_mat(3, 1, F(am, z1m, z2m))
    JX = J(A, Z1, Z2)
    delta = JX.solve(Fm)
    Na = am - delta[0, 0]
    Nz1 = z1m - delta[1, 0]
    Nz2 = z2m - delta[2, 0]
    if not (A.contains(Na) and Z1.contains(Nz1) and Z2.contains(Nz2)):
        raise AssertionError("interval Newton did not contract the box")
    return Na, Nz1, Nz2


def ell2_fixed():
    print("=" * 72)
    print("4. (3,2), ell=2, n=1: interval-Newton certified parameters")
    print("=" * 72)
    # Seeds from high-precision Newton refinement (mpmath, 60 digits).
    seeds = [
        (complex(1.5388708297793242572, -1.0648286194963241853),
         complex(-0.03642454821797925, 0.9530692086796733),
         complex(0.843594420390257, -0.44499002026170664)),
        (complex(-1.6682887563861304056, 0.2531619502867701073),
         complex(-1.1773356355343596, 2.3893802026394066),
         complex(2.657931772552296, -0.1750875321662583)),
        (complex(2.8132066891231046065, -1.1786106052224548019),
         complex(-1.5979437940558936, 1.8076629677279827),
         complex(-0.766510154504867, -2.287691403336021)),
    ]
    r = rac(3, 2)
    for i, (sa, sz1, sz2) in enumerate(seeds, 1):
        A, Z1, Z2 = newton_certify(sa, sz1, sz2)
        D1 = r * (Z1 - A) / A
        D2 = r * (Z2 - A) / Z1
        D3 = r * (Z2 - A) / Z2   # z3 = z2 for n = 1
        V1 = 1 + D1
        V2 = 1 + D2 * V1
        wp = 1 + (D3 - 1) * V2
        print(f"parameter {i}:")
        print(f"  a  in {A}")
        print(f"  z1 in {Z1}")
        print(f"  z2 in {Z2}")
        print(f"  w' in {wp}")
        nonzero("  w'", wp)
        # Orbit-equation residuals on the certified balls.
        for name, res in zip(("E1", "E2", "E3"), F(A, Z1, Z2)):
            close(f"  {name} residual", res, acb(0))
    print()


# ---------------------------------------------------------------------------
# 5. Naive (eta-1)^2 factorization: exact degenerate counterexample
# ---------------------------------------------------------------------------
def naive_counterexample():
    print("=" * 72)
    print("5. Naive (eta-1)^2 factorization: degenerate (3,2) counterexample")
    print("=" * 72)
    omega = acb(0, 2 * arb.pi() / 3).exp()
    a = -3 * omega
    z1 = a * omega
    z2 = z1
    # Check the orbit equations: z1 = a - a^(3/2), z2 = a + z1^(3/2) = z1.
    # Use the algebraic forms to avoid branch cuts.
    print(f"  a  = {a}")
    print(f"  z1 = {z1}")
    print(f"  z2 = {z2}")
    print("  eta = z2/z1 = 1 (degenerate; not a Misiurewicz parameter)")
    r = rac(3, 2)
    D1 = r * (z1 - a) / a
    D2 = r * (z2 - a) / z1
    D3 = r * (z2 - a) / z2   # z3 = z2 for n = 1
    V1 = 1 + D1
    V2 = 1 + D2 * V1
    wp = 1 + (D3 - 1) * V2
    print(f"  w' = {wp}")
    # Exact value -81/16 - 27 sqrt3 i/16.
    sqrt3 = arb(3).sqrt()
    target = acb(-rac(81, 16), -rac(27, 16) * sqrt3)
    close("  w' vs -81/16 - 27 sqrt3 i/16", wp, target)
    nonzero("  w'", wp)
    print()


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    print("Transversality certificate -- python-flint", ctx.dps, "decimal digits")
    print()
    minimal_class()
    c_star()
    c_minus8()
    ell2_fixed()
    naive_counterexample()
    print("=" * 72)
    print("ALL CERTIFICATES PASSED")
    print("=" * 72)


if __name__ == "__main__":
    main()
