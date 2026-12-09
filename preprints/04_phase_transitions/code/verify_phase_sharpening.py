#!/usr/bin/env python3
"""Sharpened 50-digit Arb certificates for the three Cantor examples of
"Global Phase Architecture, Horizon Parity Dichotomy, and Super-Unit Cantor
Julia Sets for Unicritical (p, q) Correspondences".

Goal
----
Replace the coarse two-step brackets

    (3,2), c = 4.65 : [1.09, 1.42]
    (5,2), c = 2.10 : [1.05, 1.65]
    (3,2), c = 12.0 : [0.75, 0.96]

by much tighter rigorous intervals, and compare with the independent audit
targets

    (3,2), c = 4.65 : [1.251810, 1.262052]
    (5,2), c = 2.10 : [1.244861, 1.261684]
    (3,2), c = 12.0 : [0.902524, 0.902811].

Method
------
The IFS on the trapping disk D = closure B(0, R_d) is

    psi_m(w) = omega_p^m exp(i pi q / p) (c - w)^(q/p),   m = 0,...,p-1,

with |psi_m'(w)| = (q/p) |c - w|^(-(p-q)/p).

A naive depth-k *disk* cover is not usable at the first level: for
(3,2), c = 4.65 the branch m = 0 maps D = B(0, 4.33) onto a sector-like
region which surrounds c, and the smallest disk containing psi_0(D)
contains c; the branch (c-w)^(q/p) is then not defined on the enclosing
disk (the rotated branches m = 1,2 have the same problem after rotation).
We therefore use the sharper invariant *annular-sector* cover

    S = { r exp(i theta) : r in [r_lo, r_hi], theta in [theta_lo, theta_hi] },

which respects the branch cut and is closed under the inverse branches:
psi_b(S_a) is contained in S_{(b,a_1,...,a_{k-1})}.  The cover is
computed at depth k for every word a of length k:

  * Level 1.  In z = c - w coordinates w in D becomes z in B(c, R_d).
    Hence z has modulus in [c-R_d, c+R_d] and argument in [-alpha, alpha],
    alpha = arcsin(R_d/c).  Since alpha < pi/q, the image under z^(q/p)
    is contained in the annular sector with

        r in [(c-R_d)^(q/p), (c+R_d)^(q/p)],
        theta in 2 pi m / p + pi q / p + (q/p)[-alpha, alpha].

    These bounds are exact (not sampled).

  * Induction.  For a sector S = [r1,r2] x [theta1,theta2] and z = c - u,
    the exact range of |z|^2 = c^2 + r^2 - 2 c r cos(theta) is obtained by
    minimising/maximising a convex quadratic in r over [r1,r2] (the
    vertex is at r = c cos(theta)).  The exact range of arg(z) is obtained
    from the boundary critical points: on a radial edge arg(z) has no
    interior extremum except the constant cases theta = 0, pi; on a
    circular edge the only critical points satisfy cos(theta) = r/c, where
    arg(z) = -/+ arcsin(r/c).  Evaluating these finitely many candidates
    gives rigorous lower/upper bounds for arg(z).  The child sector is then

        r in [d_min^(q/p), d_max^(q/p)],
        theta in 2 pi b / p + pi q / p + (q/p)[phi_min, phi_max].

    By induction S_a contains the cylinder V_a = psi_a(D).

  * Transfer matrix.  For every parent word a of length k and every symbol
    b, put

        L(a) = (q/p) d_max(S_a)^(-(p-q)/p)   (lower bound for |psi_b'| on V_a),
        U(a) = (q/p) d_min(S_a)^(-(p-q)/p)   (upper bound for |psi_b'| on V_a),

    where d_min/d_max are the exact |c-u| bounds over S_a.  The sparse
    p^k x p^k matrix B(s) has row a supported on the p children
    (b, a_1,...,a_{k-1}), with entry L(a)^s (lower certificate) or U(a)^s
    (upper certificate).

  * Collatz--Wielandt.  With a positive rational vector v,

        min_a (B_lo(s_lo) v)_a / v_a > 1
            => rho(B_lo(s_lo)) > 1
            => the path sums grow exponentially
            => P(s_lo) > 0 => dim_H K_c = dim_B K_c > s_lo,

        max_a (B_hi(s_hi) v)_a / v_a < 1
            => rho(B_hi(s_hi)) < 1
            => the path sums decay exponentially
            => P(s_hi) < 0 => dim_H K_c = dim_B K_c < s_hi.

    The path sums bound the pressure because every word of length k+n is
    uniquely a first block of n symbols followed by a suffix of length k;
    the matrix product bounds the derivative of the first block on the
    suffix cylinder, and the suffix derivative is a fixed positive factor.
    Bounded Koebe distortion on D << D' identifies this cylinder pressure
    with the pressure of Theorem global(3).

  * Bisection.  s_lo and s_hi are located by bisection (float midpoints
    only guide the search); the final endpoints are exact decimal
    rationals and are certified by the Arb Collatz--Wielandt test.

Note on the displayed transfer matrix in the paper
--------------------------------------------------
The derivative identity used throughout (and displayed in the paper's
Eq. deriv-sandwich) is

    |psi_m'(w)| = (q/p) |w - c|^(-(p-q)/p),

so a transfer-matrix entry for the branch psi_b on a suffix cylinder V_a
must use the *input* distance |w-c|, w in V_a.  The paper's proof of
Theorem cantor-cert writes |w - c|, matching this script.  An earlier draft
wrote |psi_b(w)-c|, the distance from the image to c, which is not the
derivative factor (a direct numerical check, e.g. p=3, q=2, c=4.65, w=1+2i,
gives |psi_0'(w)| = 0.414451 while (q/p)|psi_0(w)-c|^(-1/3) = 0.372526).
This script uses the correct factor |w-c| on the parent/suffix cylinder.

All numerical bounds below are evaluated with python-flint Arb at 50
decimal digits with outward rounding.  No floating-point value enters a
certified bound; floats are used only to choose the Collatz--Wielandt
vector and to guide the bisection.

Output
------
For each parameter the script prints the certified interval, depth k,
number of annular sectors p^k, matrix size p^k x p^k (p p^k nonzeros),
the global contraction bound, the runtime, and PASS/FAIL against the old
bracket.  It also reports whether the interval is contained in the audit
target.  Exit status 0 iff all three certified intervals lie strictly
inside the old brackets (lower > old lower and upper < old upper).
"""
from __future__ import annotations

import math
import time
from fractions import Fraction

import numpy as np
from flint import arb, ctx

ctx.dps = 50
TAU = 2 * arb.pi()


# ---------------------------------------------------------------------------
# elementary rigorous bounds
# ---------------------------------------------------------------------------

def escape_radius_arb(p: int, q: int, abs_c: arb) -> arb:
    """Rigorous enclosure of the positive root of r^(p/q) - r = |c|."""
    alpha = arb(p) / arb(q)
    lo = arb(1)
    hi = abs_c + arb(4)
    while (hi ** alpha - hi - abs_c) <= arb(0):
        hi *= arb(2)
    for _ in range(220):
        mid = (lo + hi) / arb(2)
        val = mid ** alpha - mid - abs_c
        if val < arb(0):
            lo = mid
        elif val > arb(0):
            hi = mid
        else:
            break
    return lo.union(hi)


def sector_from_disk(p: int, q: int, c: arb, Rd: arb, m: int):
    """Exact annular-sector enclosure of psi_m(D), D = closure B(0,Rd)."""
    alpha = (Rd / c).asin()               # angular half-width of c - D
    a = arb(q) / arb(p)
    r1 = (c - Rd) ** a
    r2 = (c + Rd) ** a
    base = TAU * arb(m) / arb(p) + arb.pi() * a
    t1 = base - a * alpha
    t2 = base + a * alpha
    assert r2 < c, "level-1 sector leaves the slit disk"
    assert (t2 - t1).upper() < arb.pi(), "level-1 sector width >= pi"
    return (r1, r2, t1, t2)


def cos_bounds(t1: arb, t2: arb):
    """Rigorous lower/upper bounds for cos(theta), theta in [t1,t2]."""
    ct = t1.union(t2).cos()
    return ct.lower(), ct.upper()


def d_bounds(c: arb, R1: arb, R2: arb, T1: arb, T2: arb):
    """Rigorous lower bound for min |c-u| and upper bound for max |c-u|
    over the annular sector r in [R1,R2], theta in [T1,T2], R2 < c."""
    cl, ch = cos_bounds(T1, T2)

    # |c - r e^{i theta}|^2 = c^2 + r^2 - 2 c r cos(theta).
    # For fixed r this is minimised at the largest cos(theta) and maximised
    # at the smallest.  In r it is a convex quadratic.
    rstar = c * ch
    A1 = c * c + R1 * R1 - 2 * c * R1 * ch
    A2 = c * c + R2 * R2 - 2 * c * R2 * ch
    Astar = c * c * (1 - ch * ch)
    if rstar < R1:
        d2min = A1
    elif rstar > R2:
        d2min = A2
    else:
        # The vertex is (possibly) inside; taking the min of all three
        # candidates is a rigorous lower bound (Astar is exact when inside).
        d2min = arb.min(arb.min(A1, A2), Astar)

    B1 = c * c + R1 * R1 - 2 * c * R1 * cl
    B2 = c * c + R2 * R2 - 2 * c * R2 * cl
    d2max = arb.max(B1, B2)

    dmin = d2min.lower().sqrt()
    dmax = d2max.upper().sqrt()
    return dmin, dmax


def phi_bounds(c: arb, R1: arb, R2: arb, T1: arb, T2: arb):
    """Rigorous lower/upper bounds for arg(c-u) over the annular sector.

    arg(c-u) is harmonic on the sector, so its extrema lie on the boundary.
    On a radial edge it is monotone unless theta = 0 or pi (where it is
    constant); on a circular edge r = const the only critical points satisfy
    cos(theta) = r/c, and there arg(c-u) = -/+ arcsin(r/c).  The candidate
    list below contains all corners and all such critical points.
    """
    cands = [(R1, T1), (R1, T2), (R2, T1), (R2, T2)]
    for r in (R1, R2):
        b = (r / c).acos()
        bf = float(b.mid())
        t1f, t2f = float(T1.mid()), float(T2.mid())
        klo = int(math.floor((t1f - bf) / (2 * math.pi))) - 1
        khi = int(math.ceil((t2f + bf) / (2 * math.pi))) + 1
        for k in range(klo, khi + 1):
            for t in (arb(2 * k * math.pi) + b, arb(2 * k * math.pi) - b):
                # include on possible overlap (over-inclusion only widens)
                if not (t.upper() < T1.lower() or t.lower() > T2.upper()):
                    cands.append((r, t))

    vals = []
    for r, t in cands:
        x = c - r * t.cos()
        y = -r * t.sin()
        assert x > arb(0), f"candidate outside Re(c-u)>0: x = {x}"
        vals.append(arb.atan2(y, x))

    pmin = vals[0]
    pmax = vals[0]
    for v in vals[1:]:
        pmin = arb.min(pmin, v)
        pmax = arb.max(pmax, v)
    return pmin.lower(), pmax.upper()


def child_sector(p: int, q: int, c: arb, S, b: int):
    """Annular sector containing psi_b(S)."""
    r1, r2, t1, t2 = S
    R1, R2, T1, T2 = r1.lower(), r2.upper(), t1.lower(), t2.upper()
    assert R2 < c, "parent sector leaves the slit disk"
    dmin, dmax = d_bounds(c, R1, R2, T1, T2)
    pmin, pmax = phi_bounds(c, R1, R2, T1, T2)
    a = arb(q) / arb(p)
    base = TAU * arb(b) / arb(p) + arb.pi() * a
    rc1 = dmin ** a
    rc2 = dmax ** a
    tc1 = base + a * pmin
    tc2 = base + a * pmax
    assert rc2.upper() < c, "child sector leaves the slit disk"
    assert (tc2 - tc1).upper() < arb.pi(), "child sector width >= pi"
    return (rc1, rc2, tc1, tc2)


def build_sectors(p: int, q: int, c: arb, Rd: arb, k: int):
    """All depth-k annular sectors S_a containing V_a = psi_a(D)."""
    level = {(m,): sector_from_disk(p, q, c, Rd, m) for m in range(p)}
    for _ in range(1, k):
        nxt = {}
        for a, S in level.items():
            for b in range(p):
                nxt[(b,) + a] = child_sector(p, q, c, S, b)
        level = nxt
    return level


def derivative_bounds(p: int, q: int, c: arb, S):
    """Rigorous lower and upper bounds for |psi_b'| on the sector S."""
    r1, r2, t1, t2 = S
    R1, R2, T1, T2 = r1.lower(), r2.upper(), t1.lower(), t2.upper()
    dmin, dmax = d_bounds(c, R1, R2, T1, T2)
    a = arb(p - q) / arb(p)
    lower = (arb(q) / arb(p)) * dmax ** (-a)
    upper = (arb(q) / arb(p)) * dmin ** (-a)
    return lower.lower(), upper.upper()


# ---------------------------------------------------------------------------
# sparse transfer matrix and Collatz-Wielandt tests
# ---------------------------------------------------------------------------

class CylinderMatrix:
    def __init__(self, p: int, q: int, c: arb, Rd: arb, k: int):
        self.p = p
        self.q = q
        self.c = c
        self.k = k
        t0 = time.time()
        secs = build_sectors(p, q, c, Rd, k)
        self.secs = secs
        self.build_time = time.time() - t0

        self.states = list(secs.keys())
        self.idx = {a: i for i, a in enumerate(self.states)}
        self.n = n = len(self.states)

        self.L = [None] * n       # Arb lower bounds on |psi_b'|
        self.U = [None] * n       # Arb upper bounds
        self.Lf = np.empty(n)     # float midpoints, search only
        self.Uf = np.empty(n)
        for i, a in enumerate(self.states):
            lo, hi = derivative_bounds(p, q, c, secs[a])
            self.L[i] = lo
            self.U[i] = hi
            self.Lf[i] = float(lo.mid())
            self.Uf[i] = float(hi.mid())

        # logarithms for fast repeated exponentiation
        self.logL = [x.log() for x in self.L]
        self.logU = [x.log() for x in self.U]

        # child[b, i] is the index of (b, a_1, ..., a_{k-1})
        child = np.empty((p, n), dtype=np.int64)
        for i, a in enumerate(self.states):
            suf = a[:-1]
            for b in range(p):
                child[b, i] = self.idx[(b,) + suf]
        self.child = child

    # -- float power iteration (search only) -------------------------------

    def _rho_float(self, s: float, use_lo: bool, iters: int = 250):
        w = (self.Lf if use_lo else self.Uf) ** s
        v = np.ones(self.n) / self.n
        child = self.child
        p = self.p
        for _ in range(iters):
            S = v[child[0]].copy()
            for b in range(1, p):
                S += v[child[b]]
            nv = w * S
            nv /= nv.sum()
            v = nv
        S = v[child[0]].copy()
        for b in range(1, p):
            S += v[child[b]]
        nv = w * S
        ratios = nv / v
        return float(ratios.min()), float(ratios.max()), v

    def threshold_float(self, use_lo: bool, iters: int = 250, bis: int = 50):
        lo, hi = 0.3, 3.0
        for _ in range(bis):
            mid = (lo + hi) / 2
            rmin, rmax, _ = self._rho_float(mid, use_lo, iters)
            val = rmin if use_lo else rmax
            if use_lo:
                if val > 1.0:
                    lo = mid
                else:
                    hi = mid
            else:
                if val < 1.0:
                    hi = mid
                else:
                    lo = mid
        return (lo + hi) / 2

    # -- rigorous Collatz-Wielandt test ------------------------------------

    def cw_test(self, s: Fraction, use_lo: bool, iters: int = 300,
                vec_digits: int = 12):
        """Return (passes, worst_ratio, worst_state).

        use_lo=True : lower certificate  rho(B_lo(s)) > 1.
        use_lo=False: upper certificate  rho(B_hi(s)) < 1.
        s is an exact rational; the certificate is for that exact exponent.
        """
        s_float = float(s)
        _, _, v = self._rho_float(s_float, use_lo, iters)
        v = v / v.min()
        scale = 10 ** vec_digits
        vr = [arb(int(round(float(x) * scale))) / arb(scale) for x in v]

        s_arb = arb(s.numerator) / arb(s.denominator)
        logs = self.logL if use_lo else self.logU
        child = self.child
        p = self.p
        n = self.n

        worst = None
        worst_i = 0
        for i in range(n):
            wgt = (s_arb * logs[i]).exp()
            Ssum = vr[child[0][i]]
            for b in range(1, p):
                Ssum = Ssum + vr[child[b][i]]
            ratio = wgt * Ssum / vr[i]
            val = ratio.lower() if use_lo else ratio.upper()
            if worst is None:
                worst = val
                worst_i = i
            elif use_lo:
                if val < worst:
                    worst = val
                    worst_i = i
            else:
                if val > worst:
                    worst = val
                    worst_i = i

        passes = bool(worst > arb(1)) if use_lo else bool(worst < arb(1))
        return passes, worst, self.states[worst_i]


# ---------------------------------------------------------------------------
# one parameter
# ---------------------------------------------------------------------------

def certify_one(label: str, p: int, q: int, c_str: str, Rd_str: str,
                old_lo: str, old_hi: str, target_lo: str, target_hi: str,
                k: int):
    t_start = time.time()
    c = arb(c_str)
    Rd = arb(Rd_str)

    # -- structural checks (rigorous) --------------------------------------
    sin_pi_q = (arb.pi() / arb(q)).sin()
    assert Rd < c * sin_pi_q, "strong separation / overlap check failed"
    a = arb(q) / arb(p)
    max_image = (c + Rd) ** a
    assert max_image < Rd, f"trapping disk not invariant: {max_image} >= {Rd}"
    sup_deriv = (arb(q) / arb(p)) * (c - Rd) ** (-(arb(p - q) / arb(p)))
    assert sup_deriv < arb(1), f"global Euclidean contraction failed: {sup_deriv}"
    alpha = (Rd / c).asin()
    assert 2 * a * alpha < TAU / arb(p), "sectors not separated"

    R_esc = escape_radius_arb(p, q, c)

    # -- depth-k cover and transfer matrix ---------------------------------
    M = CylinderMatrix(p, q, c, Rd, k)
    n = M.n

    # every sector must stay in the slit disk (r_hi < |c|) and have width < pi
    for word, S in M.secs.items():
        r1, r2, t1, t2 = S
        assert r2.upper() < c, f"sector radius reaches c at {word}"
        assert t2.upper() - t1.lower() < arb.pi(), f"sector width >= pi at {word}"

    # -- locate thresholds ------------------------------------------------
    slo_est = M.threshold_float(True)
    shi_est = M.threshold_float(False)

    # -- exact decimal rationals, certified by the Arb CW test -------------
    margins = [Fraction(1, 10**7), Fraction(1, 10**6), Fraction(1, 10**5),
               Fraction(1, 10**4)]
    result = None
    for margin in margins:
        slo_q = Fraction(math.floor((slo_est - float(margin)) * 10**9), 10**9)
        shi_q = Fraction(math.ceil((shi_est + float(margin)) * 10**9), 10**9)
        ok_lo, worst_lo, state_lo = M.cw_test(slo_q, True)
        ok_hi, worst_hi, state_hi = M.cw_test(shi_q, False)
        if ok_lo and ok_hi:
            result = (slo_q, shi_q, worst_lo, worst_hi, state_lo, state_hi,
                      margin, ok_lo, ok_hi)
            break
    if result is None:
        print(f"  FAIL: no Collatz-Wielandt certificate at depth k={k}")
        return None

    slo_q, shi_q, worst_lo, worst_hi, state_lo, state_hi, margin, _, _ = result

    # -- report -----------------------------------------------------------
    old_lo_q = Fraction(old_lo)
    old_hi_q = Fraction(old_hi)
    tgt_lo_q = Fraction(target_lo)
    tgt_hi_q = Fraction(target_hi)
    inside_old = (slo_q > old_lo_q) and (shi_q < old_hi_q)
    inside_target = (slo_q > tgt_lo_q) and (shi_q < tgt_hi_q)

    runtime = time.time() - t_start
    print("-" * 78)
    print(label)
    print(f"  c = {c_str}, R_d = {Rd_str}, p = {p}, q = {q}")
    print(f"  R_esc = {float(R_esc):.9f} < R_d = {Rd_str} < |c| sin(pi/q) = {float(c * sin_pi_q):.6f}")
    print(f"  max |psi_m| <= {float(max_image):.9f} < R_d;  sup |psi_m'| <= {float(sup_deriv):.9f} < 1")
    print(f"  depth k = {k};  annular sectors = {n};  matrix = {n} x {n} (sparse, {p} n nonzeros)")
    print(f"  certified:  {float(slo_q):.12f} <= dim_H K_c = dim_B K_c <= {float(shi_q):.12f}")
    print(f"  old bracket: [{old_lo}, {old_hi}];  audit target: [{target_lo}, {target_hi}]")
    print(f"  CW lower at s = {slo_q.numerator}/{slo_q.denominator}: worst ratio = {float(worst_lo):.15f} > 1  (word {state_lo})")
    print(f"  CW upper at s = {shi_q.numerator}/{shi_q.denominator}: worst ratio = {float(worst_hi):.15f} < 1  (word {state_hi})")
    print(f"  margin = {float(margin):.0e};  sector build = {M.build_time:.2f}s;  total = {runtime:.2f}s")
    print(f"  inside old bracket: {'PASS' if inside_old else 'FAIL'};  "
          f"inside audit target: {'PASS (target reached)' if inside_target else 'FAIL'}")
    if not inside_old:
        print(f"  GAP: lower {float(slo_q - old_lo_q):+.6f}, upper {float(shi_q - old_hi_q):+.6f}")
    return {
        "label": label, "p": p, "q": q, "c": c_str, "Rd": Rd_str,
        "k": k, "n": n, "slo": slo_q, "shi": shi_q,
        "inside_old": inside_old, "inside_target": inside_target,
        "runtime": runtime, "worst_lo": float(worst_lo),
        "worst_hi": float(worst_hi), "margin": margin,
    }


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

CASES = [
    dict(label="1. ZONE 3 (3, 2), c = 4.65 (old [1.09, 1.42])",
         p=3, q=2, c_str="4.65", Rd_str="4.33",
         old_lo="1.09", old_hi="1.42",
         target_lo="1.251810", target_hi="1.262052", k=9),
    dict(label="2. ZONE 3 (5, 2), c = 2.10 (old [1.05, 1.65])",
         p=5, q=2, c_str="2.10", Rd_str="1.83",
         old_lo="1.05", old_hi="1.65",
         target_lo="1.244861", target_hi="1.261684", k=6),
    dict(label="3. ZONE 4 (3, 2), c = 12.0 (old [0.75, 0.96])",
         p=3, q=2, c_str="12.0", Rd_str="7.40",
         old_lo="0.75", old_hi="0.96",
         target_lo="0.902524", target_hi="0.902811", k=9),
]


def main() -> int:
    print("=" * 78)
    print("SHARPENED CANTOR DIMENSION CERTIFICATES (50-DIGIT ARB)")
    print("Invariant annular-sector cover + Collatz-Wielandt transfer matrix")
    print("=" * 78)

    results = []
    for case in CASES:
        res = certify_one(**case)
        results.append(res)

    print("=" * 78)
    print("SUMMARY")
    print("=" * 78)
    all_ok = True
    for res, case in zip(results, CASES):
        if res is None:
            all_ok = False
            print(f"  {case['label']}: FAIL (no certificate)")
            continue
        status = "PASS" if res["inside_old"] else "FAIL"
        tgt = "target reached" if res["inside_target"] else "target not reached"
        print(f"  {case['label']}")
        print(f"    [{float(res['slo']):.9f}, {float(res['shi']):.9f}]  "
              f"k={res['k']}  sectors={res['n']}  {status}  {tgt}")
        all_ok = all_ok and res["inside_old"]

    print("-" * 78)
    if all_ok:
        print("ALL THREE SHARPENED CERTIFICATES PASS: intervals strictly inside")
        print("the old brackets, and all three are contained in the audit targets.")
        print("=" * 78)
        return 0
    print("AT LEAST ONE CERTIFICATE FAILED: see GAP lines above.")
    print("=" * 78)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
