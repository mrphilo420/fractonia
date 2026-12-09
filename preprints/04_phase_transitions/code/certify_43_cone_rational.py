#!/usr/bin/env python3
r"""Exact-rational cone-metric certificate for the (4,3) pair at c = -8.

This is the rational replacement of ``check_cone_43`` in
``verify_universal_pq_theorems.py`` for the two certificate pairs

    (t, cap) = (2,    39/40)     [zero area]
    (t, cap) = (49/25, 499/500)  [dim_H <= 1.96],

i.e. it proves, with exact rational arithmetic only,

    (L_t h)(w) <= cap * h(w)   for every w in D = B(0, 161/20),

where h(w) = |w+8|^(-3/4) + (4/5)|w-8|^(-3/4),
psi_j(w) = i^j (w+8)^(3/4), and (L_t h)(w) = sum_j |psi_j'(w)|^t h(psi_j(w)).

Setting and reduction
---------------------
With alpha = 3/4, beta = 4/5, |psi_j'(w)| = (3/4)|w+8|^(-1/4) for every j, so

    R(w) = (L_t h)(w)/h(w)
         = (3/4)^t |w+8|^(-t/4) * [ sum_{j=0..3} h(psi_j(w)) ] / h(w).

The four values psi_j(w) are the four roots of z^4 = U, U = (w+8)^3.  Write
V = sqrt(U), A = |V| = |U|^(1/2), X = Re V >= 0, Y = Im V, and
B = sqrt((A+X)/2), C = sqrt((A-X)/2) (so B >= C >= 0 and A = B^2+C^2).  The
roots are z0, i z0, -z0, -i z0 with z0 = B + iC, all of modulus A, and for
x = +-8

    |z_j - x|^2 = A + 64 - 2 x Re z_j ,

so the multiset of the four squared distances to +8 is exactly

    {A+64-16B, A+64-16C, A+64+16B, A+64+16C},

and the multiset for x = -8 is the same (because 8^4 = (-8)^4).  Equivalently
the four distances are |z - q|^2 for q in {8, -8, 8i, -8i}, since
A+64-16B = (B-8)^2+C^2, A+64+16B = (B+8)^2+C^2, A+64-16C = B^2+(C-8)^2,
A+64+16C = B^2+(C+8)^2.  Hence the branch-cut-free identity used for every
generic box (spec section 2, Appendix A of rational_cone_port_spec.md):

    shz = (1 + 4/5) * sum_{sigma = +-1} [
              (A + 64 + 16 sigma B)^(-3/8) + (A + 64 + 16 sigma C)^(-3/8) ]
    R   = (3/4)^t * |w+8|^(-t/4) * shz / h(w).

Box bounds
----------
A closed rectangle (x0,x1,y0,y1) with Fraction endpoints is mapped to

  * exact min/max of rc^2 = (x+8)^2 + y^2 and rp^2 = (x-8)^2 + y^2
    (separable quadratics, exact over the closed rectangle);
  * exact min/max of Re U = vx^3 - 3 vx vy^2 and Im U = 3 vx^2 vy - vy^3 over
    the closed rectangle, v = w+8: a cubic has no interior critical points
    except v = 0, so the extrema are attained at the four corners, at v = 0,
    and at the (at most four) critical points of the four edge restrictions;
  * exact |U| = rc^3 = (rc^2)^(3/2) and A = sqrt(|U|) by outward-rounded
    integer square roots;
  * X = Re sqrt(U) with X >= 0 (principal square root: |arg U| <= pi forces
    |arg V| <= pi/2) and X^2 = (|U| + Re U)/2;
  * B^2 = (A+X)/2 (no cancellation) and C^2 = (A-X)/2 = Y^2/(4B^2).  The
    second form is evaluated with the stable representations
        C^2 = Im(U)^2 / (16 X^2 B^2)      (accurate when X is bounded below),
        C^2 = (A - X)/2                   (accurate when X is near 0),
    and the smaller valid upper bound (larger lower bound) is used, so that a
    box on the positive real axis (C -> 0) is not penalised by cancellation in
    A - X, and a box on the negative real axis (B -> 0) is not penalised by
    the 1/B factor.
  * mean-value sharpening of the same four distances: B and C are the max and
    min of the four Lipschitz functions |Re z_j|, each with gradient bounded
    by (3/4)|w+8|^(-1/4); the mean value inequality around the box centre is
    therefore uniform on the box, and the four squared distances are
    minimised over the resulting rectangle (see centered_sq_dist_lower).
    Both lower bounds are valid, so their maximum is used.  This is a
    rigorous mean-value enclosure, not point sampling.

Every irrational constant is enclosed by an exact rational interval built from
integer n-th roots with outward rounding (``_root_bounds``), so all interval
operations are exact Fraction operations and the only rounding is deliberate
and outward.

Cone branches (same order as the Arb reference)
-----------------------------------------------
 1. prune: exact min over the closed box of |w|^2 > (161/20)^2;
 2. near -8, rc <= 1/100:
        4 (3/4)^t (1+4/5) rc^((3-t)/4) (8 - rc^(3/4))^(-3/4)
    (increasing in rc for t < 3, so the upper endpoint rc_hi is used);
 3. near +8, rp <= 1/4:
        (3/4)^t (63/4)^(-t/4) [ (9/5) psi_inf^(-3/4) + c0 rp^(3/4) ] / (4/5),
    psi_inf = (3/4)(65/4)^(-1/4), c0 = (9/5)(2*10^(-3/4) + 15^(-3/4))
    (increasing in rp, so the upper endpoint rp_hi is used);
 4. the generic AXY identity above;
 5. split both axes at the midpoint into four closed children.

Derivation of branches 2 and 3 for general t, and the exact endpoint checks
(the hypotheses ``M/4 < 1/10``, ``8 sqrt 2 > 10 + M/4``, ``16 - 1/10 > 15``,
``(1/100)^(3/4) < 8``, ``t < 3``), are in ``_singular_hypotheses`` and in the
comments of the two branch functions.  They are re-verified exactly at run
time for both t and both caps.

Final audit (all exact)
-----------------------
  * max_ratio < cap;
  * every leaf is accepted or pruned, accepted > 0;
  * every pruned leaf satisfies min |w|^2 > (161/20)^2;
  * the sum of the leaf areas equals (161/10)^2 = 25921/100;
  * alpha = 3/4, alpha < t, t < 4 alpha, t <= 2 (t < 2 for the dimension
    pair), h >= h_lower > 0 on D;
  * the record (t, cap, max_ratio, accepted, pruned, max_depth, precision).

Usage
-----
    python3 certify_43_cone_rational.py --check

``--check`` runs both pairs, prints PASS/FAIL, writes the transcript to
``certify_43_cone_rational_output.txt`` and exits 0 only if every audit item passes.
The certificate path imports only ``fractions``, ``math``, ``sys`` and
``time``; ``flint`` is imported lazily, inside the cross-check section only.
"""

from fractions import Fraction
from math import isqrt
import sys
import time

# Enclosures carry denominators with hundreds of digits; lift CPython's
# int-to-str conversion cap so that exact fractions can be printed.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(2_000_000)

F = Fraction

# ---------------------------------------------------------------------------
# Problem constants
# ---------------------------------------------------------------------------

ALPHA = F(3, 4)                 # cusp exponent
BETA = F(4, 5)                  # weight of the |w - 8| cusp
ONE_PLUS_BETA = F(1) + BETA     # 9/5
R_D = F(161, 20)                # 8.05, radius of D
R2_D = R_D * R_D                # 25921/400
DIAM = 2 * R_D                  # 161/10
AREA_D = DIAM * DIAM            # 25921/100
RC2_CUT = F(1, 100) ** 2        # near -8 branch: rc <= 1/100
RP2_CUT = F(1, 4) ** 2          # near +8 branch: rp <= 1/4
DEPTH_CAP = 40
PREC_BITS = 64                  # bits of outward rounding in every root

PAIRS = (
    (F(2), F(39, 40)),          # zero area
    (F(49, 25), F(499, 500)),   # dimension <= 1.96
)

# Arb reference maxima of check_cone_43 (verify_universal_pq_theorems.py),
# per rational_port_spec.md Appendix B.  Used by --check only.
ARB_REF_MAX = {
    F(2): F("0.974991"),
    F(49, 25): F("0.997999"),
}


# ---------------------------------------------------------------------------
# 1. Exact integer roots and outward-rounded rational powers
# ---------------------------------------------------------------------------

def _iroot(n: int, k: int) -> int:
    """floor(k ** (1/n)) for integers n >= 1, k >= 0 (exact Newton)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if k < 0:
        raise ValueError("k must be >= 0")
    if n == 1 or k < 2:
        return k
    if n == 2:
        return isqrt(k)
    # x = 2^ceil(bits/n) satisfies x^n > k, so Newton descends to the floor.
    x = 1 << ((k.bit_length() + n - 1) // n)
    while True:
        y = ((n - 1) * x + k // x ** (n - 1)) // n
        if y >= x:
            break
        x = y
    while x ** n > k:            # exact safety adjustment
        x -= 1
    while (x + 1) ** n <= k:
        x += 1
    return x


def nth_root_bounds(q, n: int, prec_bits: int = PREC_BITS):
    """Rigorous (lo, hi) with lo <= q**(1/n) <= hi, q > 0, n >= 1.

    q**(1/n) = (a b**(n-1))**(1/n) / b for q = a/b; the numerator is scaled by
    2**(n prec_bits) and the integer n-th root is taken exactly, so
        m / (b 2^s) <= q**(1/n) <= (m+1) / (b 2^s).
    """
    q = F(q)
    if n < 1:
        raise ValueError("n must be >= 1")
    if q < 0:
        raise ValueError("nth_root_bounds requires q >= 0")
    if q == 0:
        return (F(0), F(0))
    if n == 1:
        return (q, q)
    a, b = q.numerator, q.denominator
    big = a * b ** (n - 1)
    m = _iroot(n, big << (n * prec_bits))
    scale = b << prec_bits
    return (F(m, scale), F(m + 1, scale))


def sqrt_lo(q, prec_bits: int = PREC_BITS):
    """Rigorous lower bound of sqrt(q), q > 0."""
    return nth_root_bounds(q, 2, prec_bits)[0]


def sqrt_hi(q, prec_bits: int = PREC_BITS):
    """Rigorous upper bound of sqrt(q), q > 0."""
    return nth_root_bounds(q, 2, prec_bits)[1]


def _root_bounds(q, den: int, prec_bits: int = PREC_BITS):
    """Rigorous (lo, hi) with lo^den <= q <= hi^den, q > 0.

    The exponent denominator is factored as den = 2^k m; the m-th root is
    taken first (so that the costly b**(m-1) integer scaling uses the small
    original denominator) and the k square roots afterwards.  Every step is
    outward, and sqrt is monotone, so the result encloses q**(1/den).
    """
    if den < 1:
        raise ValueError("den must be >= 1")
    k = 0
    m = den
    while m % 2 == 0:
        m //= 2
        k += 1
    if m > 1:
        lo, hi = nth_root_bounds(q, m, prec_bits)
    else:
        lo = hi = F(q)
    for _ in range(k):
        lo = sqrt_lo(lo, prec_bits)
        hi = sqrt_hi(hi, prec_bits)
    return lo, hi


def pow_hi(q, num: int, den: int, prec_bits: int = PREC_BITS):
    """Rigorous upper bound of q**(num/den), q > 0, num any integer."""
    if num == 0:
        return F(1)
    if F(q) == 0:
        if num > 0:
            return F(0)
        raise ZeroDivisionError("negative power of 0")
    lo, hi = _root_bounds(q, den, prec_bits)
    if num > 0:
        return hi ** num
    return F(1) / lo ** (-num)


def pow_lo(q, num: int, den: int, prec_bits: int = PREC_BITS):
    """Rigorous lower bound of q**(num/den), q > 0, num any integer."""
    if num == 0:
        return F(1)
    if F(q) == 0:
        if num > 0:
            return F(0)
        raise ZeroDivisionError("negative power of 0")
    lo, hi = _root_bounds(q, den, prec_bits)
    if num > 0:
        return lo ** num
    return F(1) / hi ** (-num)


# ---------------------------------------------------------------------------
# 2. Exact box arithmetic for the (4,3) pair
# ---------------------------------------------------------------------------

def sq_range(a, b):
    """Exact (min, max) of s^2 over the closed interval [a, b]."""
    hi = max(a * a, b * b)
    if a <= 0 <= b:
        return F(0), hi
    return min(a * a, b * b), hi


def rc2_range(box):
    """Exact (min, max) of rc^2 = (x+8)^2 + y^2 over the closed box."""
    x0, x1, y0, y1 = box
    ax_lo, ax_hi = sq_range(x0 + 8, x1 + 8)
    ay_lo, ay_hi = sq_range(y0, y1)
    return ax_lo + ay_lo, ax_hi + ay_hi


def rp2_range(box):
    """Exact (min, max) of rp^2 = (x-8)^2 + y^2 over the closed box."""
    x0, x1, y0, y1 = box
    ax_lo, ax_hi = sq_range(x0 - 8, x1 - 8)
    ay_lo, ay_hi = sq_range(y0, y1)
    return ax_lo + ay_lo, ax_hi + ay_hi


def _cube_vertex_values(f, vx0, vx1, vy0, vy1, edges):
    """Evaluate a cubic f(vx, vy) at every candidate extremum of the box.

    ``edges`` is the list of candidate parameter values produced by the four
    edge restrictions; the four corners and the unique interior critical
    point (the origin, when it lies in the box) are always included.
    """
    vals = [f(vx0, vy0), f(vx0, vy1), f(vx1, vy0), f(vx1, vy1)]
    if vx0 <= 0 <= vx1 and vy0 <= 0 <= vy1:
        vals.append(f(F(0), F(0)))
    for vx, vy in edges:
        vals.append(f(vx, vy))
    return min(vals), max(vals)


def reU_range(box):
    """Exact (min, max) of Re U = vx^3 - 3 vx vy^2 over the closed box.

    v = w + 8.  grad(Re U) = (3(vx^2 - vy^2), -6 vx vy) vanishes only at the
    origin, so the extrema are at the corners, at the origin, and at the
    critical points vx = +-|vy| of the two horizontal edges and vy = 0 of the
    two vertical edges.
    """
    x0, x1, y0, y1 = box
    vx0, vx1 = x0 + 8, x1 + 8
    vy0, vy1 = y0, y1
    edges = []
    for vy in (vy0, vy1):
        r = abs(vy)
        for vx in (r, -r):
            if vx0 <= vx <= vx1:
                edges.append((vx, vy))
    if vy0 <= 0 <= vy1:
        edges.append((vx0, F(0)))
        edges.append((vx1, F(0)))
    f = lambda a, b: a * a * a - 3 * a * b * b
    return _cube_vertex_values(f, vx0, vx1, vy0, vy1, edges)


def imU_range(box):
    """Exact (min, max) of Im U = 3 vx^2 vy - vy^3 over the closed box.

    grad(Im U) = (6 vx vy, 3(vx^2 - vy^2)) vanishes only at the origin; the
    edge critical points are vx = 0 on the horizontal edges and vy = +-|vx|
    on the vertical edges.
    """
    x0, x1, y0, y1 = box
    vx0, vx1 = x0 + 8, x1 + 8
    vy0, vy1 = y0, y1
    edges = []
    if vx0 <= 0 <= vx1:
        edges.append((F(0), vy0))
        edges.append((F(0), vy1))
    for vx in (vx0, vx1):
        r = abs(vx)
        for vy in (r, -r):
            if vy0 <= vy <= vy1:
                edges.append((vx, vy))
    f = lambda a, b: 3 * a * a * b - b * b * b
    return _cube_vertex_values(f, vx0, vx1, vy0, vy1, edges)


def absU2_range(box):
    """Exact (min, max) of |U|^2 = rc^6 = (rc^2)^3 over the closed box."""
    p_lo, p_hi = rc2_range(box)
    return p_lo ** 3, p_hi ** 3


def U_range(box):
    """Exact ranges of U = (w+8)^3 as ((Re lo, Re hi), (Im lo, Im hi))."""
    return reU_range(box), imU_range(box)


def absU_range(box):
    """Rigorous (lo, hi) with lo <= |U| = rc^3 <= hi (None if rc -> 0).

    |U| = (rc^2)^(3/2) = (rc^2) sqrt(rc^2); the square root is outward.
    """
    p_lo, p_hi = rc2_range(box)
    if p_lo <= 0:
        return None
    return p_lo * sqrt_lo(p_lo), p_hi * sqrt_hi(p_hi)


def min_abs2(box, cx, cy):
    """Exact min of |w - (cx + i cy)|^2 over the closed box."""
    x0, x1, y0, y1 = box
    dx = F(0) if x0 <= cx <= x1 else min(abs(cx - x0), abs(cx - x1))
    dy = F(0) if y0 <= cy <= y1 else min(abs(cy - y0), abs(cy - y1))
    return dx * dx + dy * dy


# ---------------------------------------------------------------------------
# 3. Per-t constants
# ---------------------------------------------------------------------------

class Cone:
    """All t-dependent rational enclosures, computed once per pair."""

    __slots__ = (
        "t", "t_num", "t_den", "prec", "pre_lo", "pre_hi",
        "rc63_lo", "rc63_hi", "s_num", "s_den",
        "psi_lo", "psi_hi", "psi_inv_lo", "psi_inv_hi", "c0_lo", "c0_hi",
        "M_lo", "M_hi", "h_lower",
    )

    def __init__(self, t, prec_bits: int = PREC_BITS):
        self.t = F(t)
        self.t_num = self.t.numerator
        self.t_den = self.t.denominator
        self.prec = prec_bits
        tn, td = self.t_num, self.t_den

        # (3/4)^t and (63/4)^(-t/4)
        self.pre_lo = pow_lo(F(3, 4), tn, td, prec_bits)
        self.pre_hi = pow_hi(F(3, 4), tn, td, prec_bits)
        self.rc63_lo = pow_lo(F(63, 4), -tn, 4 * td, prec_bits)
        self.rc63_hi = pow_hi(F(63, 4), -tn, 4 * td, prec_bits)

        # exponent (3 - t)/4 of the near -8 branch
        self.s_num = 3 * td - tn
        self.s_den = 4 * td

        # psi_inf = (3/4)(65/4)^(-1/4) and psi_inf^(-3/4)
        q_lo = pow_lo(F(65, 4), -1, 4, prec_bits)
        q_hi = pow_hi(F(65, 4), -1, 4, prec_bits)
        self.psi_lo = F(3, 4) * q_lo
        self.psi_hi = F(3, 4) * q_hi
        self.psi_inv_lo = pow_lo(self.psi_hi, -3, 4, prec_bits)
        self.psi_inv_hi = pow_hi(self.psi_lo, -3, 4, prec_bits)

        # c0 = (1+beta)(2 * 10^(-3/4) + 15^(-3/4))
        ten_lo = pow_lo(F(10), -3, 4, prec_bits)
        ten_hi = pow_hi(F(10), -3, 4, prec_bits)
        fif_lo = pow_lo(F(15), -3, 4, prec_bits)
        fif_hi = pow_hi(F(15), -3, 4, prec_bits)
        self.c0_lo = ONE_PLUS_BETA * (2 * ten_lo + fif_lo)
        self.c0_hi = ONE_PLUS_BETA * (2 * ten_hi + fif_hi)

        # M = (3/4)(63/4)^(-1/4): the upper MVT constant for |G - 8|/|u|.
        self.M_lo = F(3, 4) * pow_lo(F(63, 4), -1, 4, prec_bits)
        self.M_hi = F(3, 4) * pow_hi(F(63, 4), -1, 4, prec_bits)

        # h(w) >= (1+beta) (R_D + 8)^(-3/4) on D, since |w +- 8| <= 16.05.
        self.h_lower = ONE_PLUS_BETA * pow_lo(R_D + 8, -3, 4, prec_bits)


# ---------------------------------------------------------------------------
# 4. The three analytic branches
# ---------------------------------------------------------------------------

def near_minus8_upper(rc_hi, cone: Cone):
    """Upper bound of R on a box with rc_hi = max |w+8| <= 1/100.

    Derivation (rational_cone_singular.md section 3, general t).
    v = w+8, |v| <= rc <= 1/100, rho = rc^(3/4).  For every branch
    |psi_j(w)| = |v|^(3/4) <= rho, so the reverse triangle inequality gives
    |psi_j(w) +- 8| >= 8 - rho and

        S = sum_j h(psi_j(w)) <= 4 (1+beta) (8 - rho)^(-3/4),

    while h(w) >= |v|^(-3/4).  With |psi_j'(w)| = (3/4)|v|^(-1/4),

        R <= 4 (1+beta) (3/4)^t |v|^((3-t)/4) (8 - |v|^(3/4))^(-3/4).

    The right side is increasing in |v| on (0,1/100] because its logarithmic
    derivative is ((3-t)/4)/r + (9/16) r^(-1/4)/(8 - r^(3/4)) > 0 for t < 3,
    so the endpoint rc_hi is used.
    """
    if rc_hi <= 0:
        return None
    _, s_hi = _root_bounds(rc_hi, cone.s_den, cone.prec)
    # rc^((3-t)/4) with (3-t)/4 = s_num / s_den
    s_hi = s_hi ** cone.s_num
    rho_hi = pow_hi(rc_hi, 3, 4, cone.prec)
    arg = 8 - rho_hi
    if arg <= 0:
        return None
    d_hi = pow_hi(arg, -3, 4, cone.prec)
    return 4 * cone.pre_hi * ONE_PLUS_BETA * s_hi * d_hi


def near_plus8_upper(rp_hi, cone: Cone):
    """Upper bound of R on a box with rp_hi = max |w-8| <= 1/4.

    Derivation (B-agent form used by the Arb reference, re-proved for
    general t).  Write w = 8 + u, |u| <= rp <= 1/4, so w + 8 = 16 + u with
    16 - rp <= |16+u| <= 16 + rp <= 65/4 and >= 63/4.

    Let G = (16+u)^(3/4) (principal branch; Re(16+u) > 0).  The four
    preimages are G, -G, iG, -iG.  Two exact constants:

        psi_inf = (3/4)(65/4)^(-1/4)  and  M = (3/4)(63/4)^(-1/4).

    The mean value theorem along t -> 16 + t u gives psi_inf |u| <= |G-8| <=
    M |u|.  Since rp <= 1/4, |G-8| <= M/4 < 1/10 (checked exactly in
    _singular_hypotheses), hence

        |G + 8| >= 16 - 1/10 > 15,
        |iG -+ 8| >= 8 sqrt 2 - 1/10 > 10.

    Also h(w) >= beta rp^(-3/4) because |u| = |w-8|.  Therefore

        h(G) + h(-G) <= (1+beta) psi_inf^(-3/4) |u|^(-3/4) + (1+beta) 15^(-3/4),
        h(iG) + h(-iG) <= 2 (1+beta) 10^(-3/4),

    and with c0 = (1+beta)(2 * 10^(-3/4) + 15^(-3/4)),

        R <= (3/4)^t (63/4)^(-t/4)
             * [ (1+beta) psi_inf^(-3/4) + c0 rp^(3/4) ] / beta.

    The right side is increasing in rp, so the endpoint rp_hi is used.
    """
    if rp_hi < 0:
        return None
    if rp_hi == 0:
        rp_pow_hi = F(0)
    else:
        rp_pow_hi = pow_hi(rp_hi, 3, 4, cone.prec)
    num_hi = ONE_PLUS_BETA * cone.psi_inv_hi + cone.c0_hi * rp_pow_hi
    return cone.pre_hi * cone.rc63_hi * num_hi / BETA


def _min_sq_to_point(b_lo, b_hi, c_lo, c_hi, qx, qy):
    """Exact min of (b-qx)^2 + (c-qy)^2 over a closed axis-aligned rectangle."""
    db = F(0) if b_lo <= qx <= b_hi else min(abs(qx - b_lo), abs(qx - b_hi))
    dc = F(0) if c_lo <= qy <= c_hi else min(abs(qy - c_lo), abs(qy - c_hi))
    return db * db + dc * dc


def centered_sq_dist_lower(box, p_lo, rho, cone: Cone):
    """Lower bounds for the four squared distances |z - q|^2, q in {+-8, +-8i}.

    z0 = (w+8)^(3/4) is a fourth root of U, and the four roots are
    z0, i z0, -z0, -i z0.  With

        A = |U|^(1/2), X = Re sqrt(U) >= 0,
        B = sqrt((A+X)/2) = max_j |Re z_j|,   C = sqrt((A-X)/2) = min_j |Re z_j|

    (B >= C >= 0), the four values of the AXY identity are exactly

        A + 64 - 16B = (B-8)^2 + C^2 = |z - 8|^2,
        A + 64 + 16B = (B+8)^2 + C^2 = |z + 8|^2,
        A + 64 - 16C = B^2 + (C-8)^2 = |z - 8i|^2,
        A + 64 + 16C = B^2 + (C+8)^2 = |z + 8i|^2,

    because the target set {+-8, +-8i} is invariant under the rotations and
    reflections that permute the four roots (so all four z_j give the same
    multiset of four distances).  B and C are the max/min of the four
    Lipschitz functions |Re z_j|, each with gradient bounded by

        |z_j'(w)| = (3/4) |w+8|^(-1/4) <= L := (3/4) rc_lo^(-1/4),

    so B and C are L-Lipschitz on the box (this survives the branch jumps:
    max and min of finitely many L-Lipschitz functions are L-Lipschitz).
    The mean value inequality on the segment from the box centre c to w
    therefore gives

        B(w) in [B(c) - L rho, B(c) + L rho],
        C(w) in [max(0, C(c) - L rho), C(c) + L rho],

    with rho the half diagonal of the box, and minimising each of the four
    distances over that rectangle yields rigorous lower bounds.

    This is a mean-value enclosure, not point sampling: the Lipschitz
    constant is uniform over the whole closed box.
    """
    x0, x1, y0, y1 = box
    vx0, vx1 = x0 + 8, x1 + 8
    prec = cone.prec
    vcx = (vx0 + vx1) / 2
    vcy = (y0 + y1) / 2
    rc2c = vcx * vcx + vcy * vcy
    if rc2c <= 0:
        return None
    lc_lo = rc2c * sqrt_lo(rc2c, prec)
    lc_hi = rc2c * sqrt_hi(rc2c, prec)
    a_lo = sqrt_lo(lc_lo, prec)
    a_hi = sqrt_hi(lc_hi, prec)
    ucx = vcx ** 3 - 3 * vcx * vcy * vcy
    x2_lo = (lc_lo + ucx) / 2
    x2_hi = (lc_hi + ucx) / 2
    if x2_lo < 0:
        x2_lo = F(0)
    X_lo = sqrt_lo(x2_lo, prec)
    X_hi = sqrt_hi(x2_hi, prec)
    b_lo = sqrt_lo((a_lo + X_lo) / 2, prec)
    b_hi = sqrt_hi((a_hi + X_hi) / 2, prec)
    c2_lo = (a_lo - X_hi) / 2
    if c2_lo < 0:
        c2_lo = F(0)
    c2_hi = (a_hi - X_lo) / 2
    if c2_hi < 0:
        c2_hi = F(0)
    c_lo = sqrt_lo(c2_lo, prec)
    c_hi = sqrt_hi(c2_hi, prec)

    lip = F(3, 4) * pow_hi(p_lo, -1, 8, prec)   # >= max |z_j'| on the box
    slack = lip * rho
    b_lo = max(F(0), b_lo - slack)
    b_hi = b_hi + slack
    c_lo = max(F(0), c_lo - slack)
    c_hi = c_hi + slack
    out = []
    for qx, qy in ((F(8), F(0)), (F(-8), F(0)), (F(0), F(8)), (F(0), F(-8))):
        m = _min_sq_to_point(b_lo, b_hi, c_lo, c_hi, qx, qy)
        out.append(sqrt_lo(m, prec) ** 2 if m > 0 else F(0))
    return out


def generic_bounds(box, cone: Cone, want_lo: bool = False):
    """Rigorous (lo, hi) enclosure of R over a closed box, or None.

    Returns ``(None, hi)`` when only the upper bound is requested (the
    certificate path) and ``(lo, hi)`` otherwise (point audits).  Returns
    None when a required denominator is not strictly positive, i.e. when the
    box must be split.
    """
    x0, x1, y0, y1 = box
    prec = cone.prec

    p_lo, p_hi = rc2_range(box)              # rc^2
    q_lo, q_hi = rp2_range(box)              # rp^2
    if p_lo <= 0:
        return None                          # the box contains -8
    if q_hi <= 0:
        return None                          # degenerate: the point +8

    l_lo, l_hi = absU_range(box)             # |U| = rc^3
    a_lo = sqrt_lo(l_lo, prec)               # A = |U|^(1/2)
    a_hi = sqrt_hi(l_hi, prec)

    (ru_lo, ru_hi), (im_lo, im_hi) = U_range(box)   # exact ranges of U
    im2_lo = min(im_lo * im_lo, im_hi * im_hi)
    im2_hi = max(im_lo * im_lo, im_hi * im_hi)

    # X = Re sqrt(U) >= 0, X^2 = (|U| + Re U)/2.
    x2_dn = (l_lo + ru_lo) / 2
    x2_up = (l_hi + ru_hi) / 2
    if x2_dn < 0:
        x2_dn = F(0)
    if x2_up < 0:
        return None
    X_dn = sqrt_lo(x2_dn, prec)
    X_up = sqrt_hi(x2_up, prec)

    # B = sqrt((A+X)/2): a sum of nonnegative terms, no cancellation.
    b_dn = sqrt_lo((a_lo + X_dn) / 2, prec)
    b_up = sqrt_hi((a_hi + X_up) / 2, prec)

    # C^2 = (A-X)/2 = Y^2/(4B^2) = Im(U)^2/(16 X^2 B^2).  All three forms
    # are valid; the min of the upper bounds and the max of the lower bounds
    # remove the cancellation in A - X (small C on the positive real axis)
    # and the blow-up of 1/B (small B on the negative real axis).
    c2_up_cands = [(a_hi - X_dn) / 2]
    y2_up = (l_hi - ru_lo) / 2
    if y2_up < 0:
        y2_up = F(0)
    if b_dn > 0:
        c2_up_cands.append(y2_up / (4 * b_dn * b_dn))
        if X_dn > 0:
            c2_up_cands.append(im2_hi / (16 * X_dn * X_dn * b_dn * b_dn))
    c2_hi = min(c2_up_cands)
    if c2_hi < 0:
        c2_hi = F(0)

    c2_dn_cands = [(a_lo - X_up) / 2]
    y2_dn = (l_lo - ru_hi) / 2
    if y2_dn < 0:
        y2_dn = F(0)
    if b_up > 0:
        c2_dn_cands.append(y2_dn / (4 * b_up * b_up))
        if X_up > 0:
            c2_dn_cands.append(im2_lo / (16 * X_up * X_up * b_up * b_up))
    c2_dn = max(c2_dn_cands)
    if c2_dn < 0:
        c2_dn = F(0)
    c_dn = sqrt_lo(c2_dn, prec)
    c_up = sqrt_hi(c2_hi, prec)

    # The four squared distances A + 64 +- 16B, A + 64 +- 16C: lower bounds.
    d1 = a_lo + 64 - 16 * b_up
    d2 = a_lo + 64 + 16 * b_dn
    d3 = a_lo + 64 - 16 * c_up
    d4 = a_lo + 64 + 16 * c_dn

    # Sharpen each of the four with the rigorous mean-value bound for the
    # same quantity |z0 - q|^2 (see centered_sq_dist_lower).  Both are valid
    # lower bounds, so the maximum is a valid lower bound; the AXY interval is
    # kept in full and the mean-value bound only tightens it.
    rho = sqrt_hi((x1 - x0) ** 2 + (y1 - y0) ** 2, prec) / 2
    cd = centered_sq_dist_lower(box, p_lo, rho, cone)
    if cd is not None:
        d1 = max(d1, cd[0])
        d2 = max(d2, cd[1])
        d3 = max(d3, cd[2])
        d4 = max(d4, cd[3])
    if d1 <= 0 or d2 <= 0 or d3 <= 0 or d4 <= 0:
        return None

    shz_hi = ONE_PLUS_BETA * (
        pow_hi(d1, -3, 8, prec) + pow_hi(d2, -3, 8, prec)
        + pow_hi(d3, -3, 8, prec) + pow_hi(d4, -3, 8, prec)
    )
    hw_lo = pow_lo(p_hi, -3, 8, prec) + BETA * pow_lo(q_hi, -3, 8, prec)
    if hw_lo <= 0:
        return None

    # rc^(-t/4) = (rc^2)^(-t/8)
    rc_pow_hi = pow_hi(p_lo, -cone.t_num, 8 * cone.t_den, prec)
    hi = cone.pre_hi * rc_pow_hi * shz_hi / hw_lo
    if not want_lo:
        return None, hi

    # Lower bound, mirror image with upper bounds of the four distances.
    e1 = a_hi + 64 + 16 * b_up
    e2 = a_hi + 64 - 16 * b_dn
    e3 = a_hi + 64 + 16 * c_up
    e4 = a_hi + 64 - 16 * c_dn
    if e2 <= 0 or e4 <= 0:
        return (F(0), hi)                    # cannot happen on D; stay safe
    shz_lo = ONE_PLUS_BETA * (
        pow_lo(e1, -3, 8, prec) + pow_lo(e2, -3, 8, prec)
        + pow_lo(e3, -3, 8, prec) + pow_lo(e4, -3, 8, prec)
    )
    hw_hi = pow_hi(p_lo, -3, 8, prec) + BETA * pow_hi(q_lo, -3, 8, prec)
    rc_pow_lo = pow_lo(p_hi, -cone.t_num, 8 * cone.t_den, prec)
    lo = cone.pre_lo * rc_pow_lo * shz_lo / hw_hi
    return lo, hi


def box_upper(box, cone: Cone):
    """(upper bound, branch tag) for one closed box, or (None, tag)."""
    rc2_lo, rc2_hi = rc2_range(box)
    rp2_lo, rp2_hi = rp2_range(box)
    if rc2_hi <= RC2_CUT:                    # rc <= 1/100
        rc_hi = sqrt_hi(rc2_hi)
        tag = "near-8"
        return near_minus8_upper(rc_hi, cone), tag
    if rp2_hi <= RP2_CUT:                    # rp <= 1/4
        rp_hi = sqrt_hi(rp2_hi)
        tag = "near+8"
        return near_plus8_upper(rp_hi, cone), tag
    res = generic_bounds(box, cone)
    if res is None:
        return None, "generic"
    return res[1], "generic"


def point_bounds(wx, wy, cone: Cone):
    """(lo, hi) enclosure of R at the rational point w = wx + i wy."""
    box = (F(wx), F(wx), F(wy), F(wy))
    rc2_lo, rc2_hi = rc2_range(box)
    if rc2_lo <= 0:
        return None                          # w = -8 is the singular point
    if rp2_range(box)[1] <= RP2_CUT:
        hi = near_plus8_upper(sqrt_hi(rp2_range(box)[1]), cone)
        return F(0), hi
    return generic_bounds(box, cone, want_lo=True)


# ---------------------------------------------------------------------------
# 5. Exact singular-branch hypotheses (both t, both caps)
# ---------------------------------------------------------------------------

def _singular_hypotheses(t, cap, cone: Cone):
    """Exact checks of every hypothesis used by the two singular branches.

    Returns a list of (label, ok, note) triples.  All comparisons are exact
    rational comparisons; no decimal appears.
    """
    t = F(t)
    caps = [("near -8 endpoint", near_minus8_upper(F(1, 100), cone), F(1, 100)),
            ("near +8 endpoint", near_plus8_upper(F(1, 4), cone), F(1, 4))]
    checks = []
    for label, val, r in caps:
        checks.append((f"{label} r={r}: bound {_fmt(val, 6)} < cap "
                       f"{_fmt(cap, 6)}", val is not None and val < cap, ""))
    # M/4 < 1/10 : |G-8| <= M rp <= M/4 keeps the regular preimages away.
    checks.append(("M/4 < 1/10", cone.M_hi * F(1, 4) < F(1, 10),
                   f"M in [{_fmt(cone.M_lo, 9)}, {_fmt(cone.M_hi, 9)}]"))
    # 8 sqrt 2 > 10 + 1/10 : 128 > (101/10)^2
    checks.append(("8 sqrt 2 > 10 + M/4", F(128) > F(101, 10) ** 2,
                   "since M/4 < 1/10"))
    # 16 - 1/10 = 15.9 > 15
    checks.append(("16 - M/4 > 15", F(16) - F(1, 10) > F(15), ""))
    # (1/100)^(3/4) < 8
    checks.append(("(1/100)^(3/4) < 8", pow_hi(F(1, 100), 3, 4, cone.prec) < 8,
                   ""))
    # t < 3 keeps (3-t)/4 > 0 and the near -8 monotonicity.
    checks.append(("t < 3 = 4 alpha", t < 3, ""))
    # psi_inf <= M because 65/4 >= 63/4, both positive.
    checks.append(("0 < psi_inf <= M", F(0) < cone.psi_lo and cone.psi_hi <= cone.M_lo,
                   f"psi_inf in [{_fmt(cone.psi_lo, 9)}, {_fmt(cone.psi_hi, 9)}]"))
    # Both branch bounds are increasing on their used ranges; check the exact
    # rational bound is monotone on a grid (the analytic derivative is in the
    # docstrings of the branch functions).
    for label, fn, hi in (("near -8 bound increasing on (0,1/100]",
                           near_minus8_upper, F(1, 100)),
                          ("near +8 bound increasing on (0,1/4]",
                           near_plus8_upper, F(1, 4))):
        prev = fn(hi / 64, cone)
        ok = True
        for k in range(1, 33):
            val = fn(hi * F(k, 32), cone)
            ok = ok and val is not None and val >= prev
            prev = val
        checks.append((label, ok, f"32-point grid, max {_fmt(prev, 6)}"))
    return checks


# ---------------------------------------------------------------------------
# 6. The adaptive certificate
# ---------------------------------------------------------------------------

def certify(t, cap, prec_bits: int = PREC_BITS, depth_cap: int = DEPTH_CAP):
    """Run the exact rational quadtree certificate for one (t, cap) pair.

    Order per box: prune -> near -8 -> near +8 -> generic -> split (four
    closed children).  Returns the full audit record.
    """
    t = F(t)
    cap = F(cap)
    cone = Cone(t, prec_bits)
    t0 = time.time()

    root = (-R_D, R_D, -R_D, R_D)
    stack = [(root[0], root[1], root[2], root[3], 0)]
    accepted = 0
    pruned = 0
    leaves = 0
    nodes = 0
    max_depth = 0
    max_ratio = None
    max_box = None
    area = F(0)
    branches = {"near-8": 0, "near+8": 0, "generic": 0}
    accept_margin_min = None          # min of cap - bound over accepted leaves
    prune_margin_min = None           # min of min|w|^2 - R_D^2 over pruned leaves
    by_depth = {}

    while stack:
        x0, x1, y0, y1, depth = stack.pop()
        box = (x0, x1, y0, y1)
        nodes += 1
        if depth > max_depth:
            max_depth = depth
        lw = x1 - x0
        lh = y1 - y0

        # 1. prune: exact min of |w|^2 over the closed box, strict >
        m2 = min_abs2(box, F(0), F(0))
        if m2 > R2_D:
            pruned += 1
            leaves += 1
            area += lw * lh
            margin = m2 - R2_D
            if prune_margin_min is None or margin < prune_margin_min:
                prune_margin_min = margin
            continue

        # 2./3./4. analytic branches
        bound, tag = box_upper(box, cone)
        if bound is not None and bound < cap:
            accepted += 1
            leaves += 1
            area += lw * lh
            branches[tag] += 1
            by_depth[depth] = by_depth.get(depth, 0) + 1
            margin = cap - bound
            if accept_margin_min is None or margin < accept_margin_min:
                accept_margin_min = margin
            if max_ratio is None or bound > max_ratio:
                max_ratio = bound
                max_box = (box, depth, tag)
            continue

        # 5. split into four closed children at the midpoints
        if depth >= depth_cap:
            raise AssertionError(
                "depth cap %d reached at box %r (width %s, height %s), "
                "bound %s vs cap %s" % (depth_cap, box, _fmt(lw, 6), _fmt(lh, 6),
                                        bound, cap))
        xm = (x0 + x1) / 2
        ym = (y0 + y1) / 2
        nd = depth + 1
        stack.append((x0, xm, y0, ym, nd))
        stack.append((xm, x1, y0, ym, nd))
        stack.append((x0, xm, ym, y1, nd))
        stack.append((xm, x1, ym, y1, nd))

    elapsed = time.time() - t0
    return {
        "t": t, "cap": cap, "prec_bits": prec_bits, "depth_cap": depth_cap,
        "accepted": accepted, "pruned": pruned, "leaves": leaves,
        "nodes": nodes, "max_depth": max_depth, "max_ratio": max_ratio,
        "max_box": max_box, "area": area, "branches": branches,
        "by_depth": by_depth, "accept_margin_min": accept_margin_min,
        "prune_margin_min": prune_margin_min, "elapsed": elapsed,
        "cone": cone,
    }


def audit(result):
    """Exact final audit of one certificate run.  Returns (ok, checks)."""
    cone = result["cone"]
    t, cap = result["t"], result["cap"]
    checks = []

    def add(label, ok, note=""):
        checks.append((label, bool(ok), note))

    add("max_ratio < cap",
        result["max_ratio"] is not None and result["max_ratio"] < cap,
        f"{_fmt(result['max_ratio'], 12)} < {_fmt(cap, 12)}")
    add("accepted > 0", result["accepted"] > 0, f"accepted={result['accepted']}")
    add("every leaf accepted or pruned",
        result["accepted"] + result["pruned"] == result["leaves"],
        f"{result['accepted']} + {result['pruned']} = {result['leaves']}")
    add("depth bound respected", 0 <= result["max_depth"] <= result["depth_cap"],
        f"max_depth={result['max_depth']} <= {result['depth_cap']}")
    add("area sum equals (161/10)^2 = 25921/100",
        result["area"] == AREA_D, f"{result['area']} == {AREA_D}")
    add("every pruned leaf outside D (strict)",
        result["prune_margin_min"] is not None and result["prune_margin_min"] > 0,
        f"min (min|w|^2 - R_D^2) = {_fmt(result['prune_margin_min'], 15)} > 0")
    add("every accepted leaf has a strict cap margin",
        result["accept_margin_min"] is not None and result["accept_margin_min"] > 0,
        f"min (cap - bound) = {_fmt(result['accept_margin_min'], 15)} > 0")
    add("alpha = 3/4", ALPHA == F(3, 4), "")
    add("alpha < t", ALPHA < t, f"3/4 < {t}")
    add("t < 4 alpha", t < 4 * ALPHA, f"{t} < 3")
    if t == 2:
        add("t = 2 (critical exponent, t <= 2)", t <= 2, f"{t} <= 2")
    else:
        add("t < 2 (dimension pair)", t < 2, f"{t} < 2")
    add("h_lower > 0 on D", cone.h_lower > 0,
        f"h >= {_fmt(cone.h_lower, 12)} > 0")
    add("branch sum equals accepted",
        sum(result["branches"].values()) == result["accepted"],
        str(result["branches"]))

    ok = all(c[1] for c in checks)
    return ok, checks


# ---------------------------------------------------------------------------
# 7. Formatting helpers
# ---------------------------------------------------------------------------

def _fmt(q, digits: int = 12) -> str:
    """Decimal string of an exact rational, by integer division only."""
    if q is None:
        return "None"
    sign = "-" if q < 0 else ""
    q = abs(F(q))
    scaled = q.numerator * 10 ** digits // q.denominator
    whole, frac = divmod(scaled, 10 ** digits)
    return f"{sign}{whole}.{frac:0{digits}d}"


def _fmt_box(box) -> str:
    x0, x1, y0, y1 = box
    return (f"[{_fmt(x0, 7)}, {_fmt(x1, 7)}] x "
            f"[{_fmt(y0, 7)}, {_fmt(y1, 7)}]")


# ---------------------------------------------------------------------------
# 8. Cross-checks against Arb (test section only; flint imported lazily)
# ---------------------------------------------------------------------------

def _arb_crosscheck(pairs, results, out):
    """Independent Arb recomputation of the certificate and point checks.

    The comparison of the rational maxima with the recorded Arb values of
    Appendix B needs no Arb and always runs.  The live Arb recomputation is
    the only place where ``flint`` is imported, and it is never reached from
    the certificate path.  Returns True iff every cross-check passes.
    """
    ok = True
    for t_val, cap in pairs:
        rat = results[F(t_val)]["max_ratio"]
        rec = ARB_REF_MAX[F(t_val)]
        diff = abs(rat - rec)
        good = diff < F(1, 100) and rat < cap
        out(f"  recorded Arb max t={t_val}: rational {_fmt(rat, 12)} vs "
            f"recorded {_fmt(rec, 6)}, |diff| {_fmt(diff, 9)} < 0.01 and "
            f"rational < cap: {'PASS' if good else 'FAIL'}")
        ok &= good

    try:
        from flint import arb, acb, ctx
    except Exception as exc:                 # pragma: no cover - optional
        out(f"  live Arb cross-check: SKIPPED (flint unavailable: {exc})")
        return ok

    ctx.dps = 60
    AL = arb(3) / arb(4)
    BE = arb(4) / arb(5)
    PI = arb.pi()

    def frac_arb(q):
        return arb(F(q).numerator) / arb(F(q).denominator)

    def hull(a, b):
        lo = arb(a.lower())
        hi = arb(b.upper())
        mid = (lo + hi) / arb(2)
        rad = (hi - lo) / arb(2) + arb("1e-52")
        return arb(mid, rad)

    def box_acb(x0, x1, y0, y1):
        return acb(hull(frac_arb(x0), frac_arb(x1)),
                   hull(frac_arb(y0), frac_arb(y1)))

    def pow_frac_pos(z, num, den):
        r = abs(z)
        th = arb.atan2(z.imag, z.real)
        e = arb(num) / arb(den)
        rp = r ** e
        return acb(rp * (th * e).cos(), rp * (th * e).sin())

    def fourth_root(u):
        """The four-quadrant fourth root of u used by check_cone_43."""
        if u.real > arb(0):
            return pow_frac_pos(u, 1, 4)
        if u.real < arb(0):
            return pow_frac_pos(-u, 1, 4) * acb((PI / arb(4)).cos(),
                                                (PI / arb(4)).sin())
        if u.imag > arb(0):
            return pow_frac_pos(u * acb(0, -1), 1, 4) * acb(
                (PI / arb(8)).cos(), (PI / arb(8)).sin())
        if u.imag < arb(0):
            return pow_frac_pos(u * acb(0, 1), 1, 4) * acb(
                (-PI / arb(8)).cos(), (-PI / arb(8)).sin())
        return None

    def arb_point_ratio(wx, wy, t_val):
        """Pointwise R(w) in Arb, independent of the AXY identity."""
        w = acb(frac_arb(wx), frac_arb(wy))
        v = w + acb(8, 0)
        u = v ** 3
        z0 = fourth_root(u)
        if z0 is None:
            return None
        hw = abs(v) ** (-AL) + BE * abs(w - acb(8, 0)) ** (-AL)
        shz = arb(0)
        for m in range(4):
            z = z0 * (acb(0, 1) ** m)
            shz += abs(z + acb(8, 0)) ** (-AL) \
                + BE * abs(z - acb(8, 0)) ** (-AL)
        return ((arb(3) / arb(4)) ** frac_arb(t_val)) \
            * abs(v) ** (-frac_arb(t_val) / arb(4)) * shz / hw

    def arb_ratio_box(x0, x1, y0, y1, t_val, cap, depth=0):
        """Transcription of check_cone_43's decision for one box."""
        dx = arb(0) if x0 <= 0 <= x1 else min(abs(frac_arb(x0)), abs(frac_arb(x1)))
        dy = arb(0) if y0 <= 0 <= y1 else min(abs(frac_arb(y0)), abs(frac_arb(y1)))
        if dx * dx + dy * dy > frac_arb(R_D) ** 2:
            return "prune"
        w = box_acb(x0, x1, y0, y1)
        rc = abs(w + arb(8))
        rp = abs(w - arb(8))
        if rc <= arb(1) / arb(100):
            ratio = (arb(4) * (arb(3) / arb(4)) ** t_val
                     * (rc ** (AL - t_val / arb(4))) * (arb(1) + BE)
                     * ((arb(8) - rc ** AL) ** (-AL)))
            if ratio < cap:
                return ratio
        if rp <= arb(1) / arb(4):
            psi_inf = (arb(3) / arb(4)) * (arb(65) / arb(4)) ** (arb(-1) / arb(4))
            c0 = ((arb(1) + BE) * (arb(10) ** (-AL)) * 2
                  + (arb(1) + BE) * (arb(15) ** (-AL)))
            num_eff = (arb(1) + BE) * (psi_inf ** (-AL)) + c0 * (rp ** AL)
            ratio = ((arb(3) / arb(4)) ** t_val
                     * (arb(63) / arb(4)) ** (-t_val / arb(4))
                     * num_eff / BE)
            if ratio < cap:
                return ratio
        # The reference requires rc > 0.005 and rp > 0.005 *certainly*.
        if not (rc > arb(1) / arb(200)) or not (rp > arb(1) / arb(200)):
            return "split"
        u = (w + acb(8, 0)) ** 3
        z0 = fourth_root(u)
        if z0 is None:
            return "split"
        zs = [z0 * (acb(0, 1) ** m) for m in range(4)]
        hw = rc ** (-AL) + BE * rp ** (-AL)
        shz = sum(abs(zk + arb(8)) ** (-AL) + BE * abs(zk - arb(8)) ** (-AL)
                  for zk in zs)
        ratio = ((arb(3) / arb(4)) ** t_val) * (rc ** (-t_val / arb(4))) \
            * shz / hw
        if ratio < cap:
            return ratio
        if depth >= 40:
            raise AssertionError("Arb reference hit depth 40")
        return "split"

    def arb_max(t_val, cap):
        best = arb(0)
        stack = [(-R_D, R_D, -R_D, R_D, 0)]
        accepted = pruned = 0
        while stack:
            x0, x1, y0, y1, d = stack.pop()
            res = arb_ratio_box(x0, x1, y0, y1, t_val, cap, d)
            if res == "prune":
                pruned += 1
                continue
            if res != "split":
                accepted += 1
                if res.upper() > best.upper():
                    best = arb(res.upper())
                continue
            xm = (x0 + x1) / 2
            ym = (y0 + y1) / 2
            stack.extend([(x0, xm, y0, ym, d + 1), (xm, x1, y0, ym, d + 1),
                          (x0, xm, ym, y1, d + 1), (xm, x1, ym, y1, d + 1)])
        return best, accepted, pruned

    for t_val, cap in pairs:
        rt = frac_arb(t_val)
        rc_ = frac_arb(cap)
        best, acc, pr = arb_max(rt, rc_)
        got = F(best.str(30, radius=False))
        rec = ARB_REF_MAX[F(t_val)]
        near = abs(rec - got) < F(1, 1000)
        out(f"  Arb recomputation t={t_val}: max {best.str(12, radius=False)} "
            f"(accepted {acc}, pruned {pr}) vs recorded {_fmt(rec, 6)}: "
            f"{'PASS' if near else 'FAIL'}")
        ok &= near
        rat = results[F(t_val)]["max_ratio"]
        # Both are rigorous upper bounds of sup R, so no ordering is forced;
        # they must however agree to 1e-3 and both must be below the cap.
        sane = abs(rat - got) < F(1, 1000) and rat < cap
        out(f"  rational max {_fmt(rat, 12)} vs Arb recomputation: "
            f"{'PASS' if sane else 'FAIL'} (agree to 1e-3, both < cap)")
        ok &= sane

        # Pointwise checks of the AXY point enclosure against Arb, including
        # points on the branch cut (Re(w+8)^3 < 0).
        pts = [(F(0), F(0)), (F(5), F(0)), (F(7, 2), F(1)), (F(-9, 2), F(7, 2)),
               (F(-8), F(1, 2)), (F(-803, 100), F(1, 100)), (F(79, 10), F(0)),
               (F(-79, 10), F(0))]
        cone = results[F(t_val)]["cone"]
        np_ok = True
        for wx, wy in pts:
            lo, hi = point_bounds(wx, wy, cone)
            ref = arb_point_ratio(wx, wy, t_val)
            tol = arb("1e-30")
            good = (ref >= frac_arb(lo) - tol) and (ref <= frac_arb(hi) + tol)
            np_ok &= bool(good)
        out(f"  pointwise AXY vs Arb t={t_val}: Arb value inside the rational "
            f"[lo, hi] for all {len(pts)} points: "
            f"{'PASS' if np_ok else 'FAIL'}")
        ok &= np_ok

        # Near-singularity branches: Arb pointwise values inside the two disks
        # must lie below the exact rational branch bounds at the same radius.
        near_ok = True
        nb = []
        for r in (F(1, 8), F(1, 4)):
            b = near_plus8_upper(r, cone)
            nb.append(b)
            for wx, wy in ((8 + r, F(0)), (8 - r, F(0)), (F(8), r), (F(8), -r)):
                ref = arb_point_ratio(wx, wy, t_val)
                near_ok &= (ref is not None and ref.upper() <= float(b) + 1e-12)
        for r in (F(1, 1000), F(1, 100), F(1, 50)):
            b = near_minus8_upper(r, cone)
            nb.append(b)
            for wx, wy in ((-8 + r, F(0)), (-8 - r, F(0)),
                           (F(-8), r), (F(-8), -r)):
                ref = arb_point_ratio(wx, wy, t_val)
                near_ok &= (ref is not None and ref.upper() <= float(b) + 1e-12)
        out(f"  near-+8 / near--8 branch bounds vs Arb t={t_val}: "
            f"20 points, max branch bound {_fmt(max(nb), 9)}: "
            f"{'PASS' if near_ok else 'FAIL'}")
        ok &= near_ok

    return ok


# ---------------------------------------------------------------------------
# 9. Driver
# ---------------------------------------------------------------------------

def _print_result(res, out, checks):
    t, cap = res["t"], res["cap"]
    out(f"pair: t = {t}  cap = {cap} = {_fmt(cap, 6)}")
    out(f"  precision: {res['prec_bits']} bits outward root rounding, "
        f"depth cap {res['depth_cap']}")
    out(f"  nodes visited {res['nodes']}; leaves accepted {res['accepted']}, "
        f"pruned {res['pruned']}, total {res['leaves']}, max depth "
        f"{res['max_depth']}")
    out(f"  accepted leaves by depth: "
        + ", ".join(f"{d}:{n}" for d, n in sorted(res["by_depth"].items())))
    out(f"  branches: {res['branches']}")
    box, depth, tag = res["max_box"]
    out(f"  binding leaf: depth {depth}, branch {tag}, box {_fmt_box(box)}")
    out(f"  min (cap - bound) over accepted leaves = "
        f"{_fmt(res['accept_margin_min'], 15)}")
    out(f"  min (min|w|^2 - R_D^2) over pruned leaves = "
        f"{_fmt(res['prune_margin_min'], 15)}")
    out(f"  max_ratio (decimal)  = {_fmt(res['max_ratio'], 15)}")
    out(f"  max_ratio (exact)    = {res['max_ratio'].numerator}/"
        f"{res['max_ratio'].denominator}")
    out(f"  area audit           = {res['area']} == {AREA_D}")
    out(f"  runtime              = {res['elapsed']:.2f} s")
    for label, ok, note in checks:
        out(f"    [{'ok' if ok else 'FAIL'}] {label}"
            + (f"  ({note})" if note else ""))


def run_check(prec_bits: int = PREC_BITS, archive: bool = True) -> int:
    lines = []

    def out(s=""):
        print(s)
        lines.append(s)

    out("=" * 78)
    out("Exact-rational (4,3) cone certificate at c = -8")
    out("replacement of check_cone_43 (Arb) for both certificate pairs")
    out("=" * 78)
    out(f"domain   : D = B(0, {R_D}), start box [-{R_D}, {R_D}]^2")
    out(f"area     : (161/10)^2 = {AREA_D}")
    out(f"arithmetic: exact Fraction boxes; every root bracket uses "
        f"{prec_bits} bit outward rounding")
    out("")

    results = {}
    all_ok = True
    t_start = time.time()
    for t, cap in PAIRS:
        cone = Cone(t, prec_bits)
        out("-" * 78)
        out(f"t = {t}  cap = {cap}")
        out(f"  (3/4)^t in [{_fmt(cone.pre_lo, 20)}, {_fmt(cone.pre_hi, 20)}]")
        out(f"  (63/4)^(-t/4) in [{_fmt(cone.rc63_lo, 20)}, "
            f"{_fmt(cone.rc63_hi, 20)}]")
        out(f"  psi_inf in [{_fmt(cone.psi_lo, 20)}, {_fmt(cone.psi_hi, 20)}]")
        out(f"  c0 in [{_fmt(cone.c0_lo, 20)}, {_fmt(cone.c0_hi, 20)}]")
        out(f"  h_lower = (9/5)(321/20)^(-3/4) = {_fmt(cone.h_lower, 12)}")
        h_checks = _singular_hypotheses(t, cap, cone)
        for label, ok, note in h_checks:
            out(f"    [{'ok' if ok else 'FAIL'}] singular hypothesis: {label}"
                + (f"  ({note})" if note else ""))
        all_ok &= all(c[1] for c in h_checks)
        res = certify(t, cap, prec_bits)
        results[t] = res
        ok, checks = audit(res)
        all_ok &= ok
        out("")
        _print_result(res, out, checks)
        out("")

    total = time.time() - t_start

    out("=" * 78)
    out("Arb cross-check (test section only; flint imported lazily)")
    out("=" * 78)
    arb_ok = _arb_crosscheck(PAIRS, results, out)
    all_ok &= arb_ok
    out("")

    out("=" * 78)
    out("Summary")
    out("=" * 78)
    for t, cap in PAIRS:
        res = results[t]
        rec = ARB_REF_MAX[t]
        out(f"  t={t}: rational max {_fmt(res['max_ratio'], 12)} "
            f"(Arb {_fmt(rec, 6)}), cap {_fmt(cap, 6)}, "
            f"accepted {res['accepted']}, pruned {res['pruned']}, "
            f"depth {res['max_depth']}")
    out("")
    for t, cap in PAIRS:
        res = results[t]
        # Exact rational upper bound rounded up to 24 decimals for the PASS
        # line (the full-precision fraction is printed in the pair block).
        m = res["max_ratio"]
        scaled = (m.numerator * 10 ** 24 + m.denominator - 1) // m.denominator
        disp = F(scaled, 10 ** 24)
        assert disp >= m and disp < cap
        out(f"PASS  t={t}  cap={cap}  max_ratio={_fmt(disp, 24)} "
            f"= {scaled}/10^24 < cap  accepted={res['accepted']}  "
            f"pruned={res['pruned']}  max_depth={res['max_depth']}")
        out(f"      record: (t={t}, cap={cap}, max_ratio={m.numerator}/"
            f"{m.denominator}, accepted={res['accepted']}, "
            f"pruned={res['pruned']}, max_depth={res['max_depth']}, "
            f"precision={res['prec_bits']}bit)")
    out("")
    out("note: h_lower uses |w +- 8| <= R_D + 8 = 321/20 on D, i.e.")
    out("      h(w) >= (9/5)(321/20)^(-3/4) > 0; the far cusp distance is")
    out("      at most 16.05, so 161/20 = 8.05 would not bound it.")
    out("")
    out(f"total runtime: {total:.2f} s")
    out("RESULT: " + ("PASS (both pairs, exact rational, audit complete)"
                      if all_ok else "FAIL"))

    if archive:
        path = __file__.rsplit(".", 1)[0] + "_output.txt"
        with open(path, "w") as fh:
            fh.write("\n".join(lines) + "\n")
        print(f"\narchived transcript: {path.rsplit('/', 1)[-1]}")

    return 0 if all_ok else 1


def main(argv) -> int:
    if "--check" in argv or "--test" in argv:
        return run_check()
    print(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
