"""Rigorous Arb/acb primitives for the M2 + M4 collision certificate.

All arithmetic is outward rounded by python-flint (Arb).  There is no
double-precision fallback in any decision: a cell is either *excluded* by a
ball-certified escape computation, or kept (which is always a sound cover
element, because the test is one-sided).

Escape criterion
----------------
For the correspondence (w-c)^2 = z^3 the forward branches of z are
c +- sqrt(z^3).  If |z| > R and R^(3/2) - R - 3 > 0 then every forward image
w satisfies |w| >= |z|^(3/2) - 3 > |z| > R, so the modulus strictly increases
and z escapes.  Hence K is contained in the closed disk B(0,R) for every such
R.  A ball Q is *excluded* when every forward branch of every point of Q
leaves B(0,R) within N steps.

The implementation propagates a disk (acb centre, scalar radius):

  cube:  im(z^3)  subset  B(z0^3, 3 (|z0|+r)^2 r)
  sqrt:  im(sqrt) subset  B(sqrt(u0), (r_u + rad u)/(2 sqrt(min|u|)))

where min|u| > 0 is checked rigorously; if the cube image can contain 0 the
branch is not pruned (the cell is kept).  Both signs are always expanded, so
both square-root branches are covered.
"""
from flint import arb, acb, ctx

ctx.prec = 160

SQ3 = arb(3).sqrt()
C = acb(arb(3) / 2, -3 * SQ3 / 2)      # c_M = 3/2 - 3 sqrt3/2 i
CB = acb(arb(3) / 2, 3 * SQ3 / 2)      # cbar = 3/2 + 3 sqrt3/2 i
D = CB - C                              # 3 sqrt3 i
MU = acb(arb(1) / 3, -arb(1) / (3 * SQ3))   # (2/(3sqrt3)) e^{-i pi/6}

# ---------------------------------------------------------------------------
# escape radii
# ---------------------------------------------------------------------------
# exact root r* of r^(3/2) - r - 3 = 0, bracketed by two decimals; g is
# strictly increasing for r > 4/9, so a sign change brackets the root.
R_LO = arb("3.47340202183585")
R_HI = arb("3.47340202183587")


def _g(r):
    return r * r.sqrt() - r - 3


assert _g(R_LO) < 0, "R_LO is not below the escape root"
assert _g(R_HI) > 0, "R_HI is not above the escape root"
R_ESC = arb("3.47340202183586")        # contains the exact root

# Test radius: any R with R^(3/2) > R + 3 is a valid escape radius.  We use a
# slightly larger value than the root so that R^(3/2) - R - 3 is comfortably
# positive in ball arithmetic.
R_TEST = arb("3.4735")
assert _g(R_TEST) > 0, "R_TEST fails the escape inequality"

# derived lens data (rigorous)
LENS_INNER = 2 * arb(3) - R_ESC.upper()   # lower bound 6 - R_esc
LENS_OUTER = R_ESC.upper()                 # upper bound R_esc
LENS_HALF_ANGLE = (arb(3) / R_ESC).acos()  # acos(3/R_esc)


def acb_rad(b):
    """Upper bound on the acb ball radius (rectangle half-width)."""
    return max(b.real.rad(), b.imag.rad())


def ball_acb(centre, rad):
    """acb rectangle containing the disk B(centre, rad)."""
    return acb(centre.real + arb(0, rad), centre.imag + arb(0, rad))


def escape_disk(centre, rad, maxdepth=40, maxfront=400, resc=R_TEST):
    """Certified escape test for the disk B(centre, rad).

    Returns (excluded, depth, reason).
      excluded=True  : every forward branch of every point escapes; reason
                       is "excluded".
      excluded=False : the test did not prove exclusion; reason is one of
                       "frontier" (maxdepth), "maxfront", or "critical"
                       (a branch ball could contain a critical point).
    The False case is always a sound cover element.
    """
    frontier = [(centre, rad)]
    for depth in range(maxdepth):
        new = []
        for b, rr in frontier:
            # whole disk outside the escape disk?
            if b.abs_lower() - rr > resc:
                continue
            u = b * b * b
            # mean-value radius of z^3 on the disk
            ru = rr * 3 * (b.abs_upper() + rr) ** 2
            low = u.abs_lower() - ru
            if low <= 0:
                # the cube image may contain 0: sqrt is not univalent here.
                # Keep the parent cell; no exclusion is claimed.
                new.append((b, rr))
                continue
            s = u.sqrt()
            rs = (ru + acb_rad(u)) / (2 * low.sqrt())
            for sign in (1, -1):
                w = C + s if sign == 1 else C - s
                if w.abs_lower() - rs > resc:
                    continue
                new.append((w, rs))
        if not new:
            return True, depth + 1, "excluded"
        if len(new) > maxfront:
            return False, depth, "maxfront"
        frontier = new
    return False, maxdepth, "frontier"


# ---------------------------------------------------------------------------
# rigorous bounds for the Koenigs series
# ---------------------------------------------------------------------------
# phi is the Koenigs coordinate at cbar: phi(g(x)) = mu phi(x), phi'(0)=1.
# On |x| <= R0 = 2 the binomial majorant gives
#     |g(x) - mu x| <= A |x|^2,
#     A = (|cbar|/|d|^2) sum_{n>=2} |binom(2/3,n)| (R0/|d|)^(n-2)
#       <= (1/81) / (1 - R0/|d|),
# because |cbar|/|d|^2 = 1/9 and |binom(2/3,n)| <= |binom(2/3,2)| = 1/9
# for n >= 2 (the binomial coefficients decay monotonically for alpha=2/3).
# With rho' = rho + A R0 and
#     Cerr = (A/rho) / (1 - rho'^2/rho),
# the contraction argument for h_n = mu^{-n} g^n(x) gives
#     |phi(x) - x| <= Cerr |x|^2        (|x| <= R0),
# hence |phi(x)| <= R0 + Cerr R0^2 =: M_PHI.
R0_TAIL = arb(2)


def _phi_local_constants():
    A = (arb(1) / 81) / (1 - R0_TAIL / D.abs_lower())
    rho = MU.abs_lower()
    rho_p = rho + A * R0_TAIL
    assert rho_p < 1, "contraction constant is not < 1"
    cerr = (A / rho) / (1 - rho_p ** 2 / rho)
    M = R0_TAIL + cerr * R0_TAIL ** 2
    return A, cerr, M


PHI_A, PHI_CERR, M_PHI = _phi_local_constants()


def phi_tail(r, N):
    """|phi(x) - sum_{n<N} q_n x^n| for |x| <= r (Cauchy majorant)."""
    x = r / R0_TAIL
    return M_PHI * x ** N / (1 - x)


def phi_der_tail(r, N):
    """sum_{n>=N} n |q_n| r^(n-1) for |x| <= r (Cauchy majorant)."""
    x = r / R0_TAIL
    # sum_{n>=N} n x^(n-1) = x^(N-1) (N/(1-x) + x/(1-x)^2)
    return (M_PHI / R0_TAIL) * x ** (N - 1) * (
        N / (1 - x) + x / (1 - x) ** 2
    )


def tau_sup_on_disk(N, r=arb("1.2"), R=arb(2)):
    """Rigorous bound for |tau(x)| on |x| <= r.

    tau is entire on |x| < |d|; the triangle sum of its Taylor series at 0 is
    combined with a Cauchy tail from a coarse bound on the square |x| <= R.
    """
    t = tau_series(N)
    T = arb(0)
    for n in range(1, N):
        T += t[n].abs_upper() * r ** n
    xs = acb(arb(0, R), arb(0, R))
    us = xs / D
    hs = (1 + us).root(3) ** 2
    vs = (2 - hs).sqrt() ** 3
    Ms = (C + D * vs).abs_upper()
    T += Ms * (r / R) ** N / (1 - r / R)
    return T


def S_sup_bound(N, r=arb("1")):
    """Rigorous bound for |S(z)| on |z| <= r (r <= 1, so phi^{-1} is in
    |x| < 1.2 by the quadratic bound for phi)."""
    T = tau_sup_on_disk(N)
    assert T < R0_TAIL, "tau bound exceeds the phi quadratic disk"
    return T + PHI_CERR * T ** 2


# ---------------------------------------------------------------------------
# power-series engine in Arb (ported from ../series.py)
# ---------------------------------------------------------------------------
def binom_series(alpha, N):
    """coefficients of (1+u)^alpha, u^0..u^N-1; alpha is an arb."""
    a = [acb(1)]
    for n in range(1, N):
        a.append(a[-1] * (alpha - (n - 1)) / n)
    return a


def mul(f, g, N):
    r = [acb(0)] * N
    for i, fi in enumerate(f[:N]):
        if fi.is_zero():
            continue
        for j in range(N - i):
            gj = g[j]
            if not gj.is_zero():
                r[i + j] += fi * gj
    return r


def compose(f, g, N):
    """f o g, g[0] = 0."""
    assert g[0].abs_upper() < arb("1e-40")
    res = [acb(0)] * N
    P = [acb(0)] * N
    P[0] = acb(1)
    for k in range(min(len(f), N)):
        if not f[k].is_zero():
            for i in range(N):
                res[i] += f[k] * P[i]
        if k + 1 < N:
            P = mul(P, g, N)
    return res


def reversion(f, N):
    """g with f(g(x)) = x, f(0)=0, f'(0)!=0."""
    q = [acb(0)] * N
    q[0] = acb(1)
    for i in range(1, N):
        q[i] = f[i + 1] / f[1] if i + 1 < len(f) else acb(0)
    inv = [acb(0)] * N
    inv[0] = 1 / q[0]
    for n in range(1, N):
        s = acb(0)
        for k in range(1, n + 1):
            s += q[k] * inv[n - k]
        inv[n] = -s / q[0]
    h = [x / f[1] for x in inv]
    g = [acb(0)] * N
    P = [acb(0)] * N
    P[0] = acb(1)
    for n in range(1, N):
        P = mul(P, h, N)
        g[n] = P[n - 1] / n
    return g


def psi0_series(N):
    b = binom_series(arb(2) / 3, N)
    g = [acb(0)] * N
    for n in range(1, N):
        g[n] = CB * b[n] / D ** n
    return g


def phi_series(N):
    g = psi0_series(N)
    P = [[acb(0)] * N for _ in range(N)]
    P[1] = g[:N]
    for k in range(2, N):
        P[k] = mul(P[k - 1], g, N)
    q = [acb(0)] * N
    q[1] = acb(1)
    for n in range(2, N):
        s = acb(0)
        for k in range(1, n):
            s += q[k] * P[k][n]
        q[n] = -s / (g[1] ** n - MU)
    return q


def tau_series(N):
    b = binom_series(arb(2) / 3, N)
    w = [acb(0)] * N
    w[0] = 2 - b[0]
    for n in range(1, N):
        w[n] = -b[n]
    a = binom_series(arb(3) / 2, N)
    z = [w[n] if n else acb(0) for n in range(N)]
    z[0] = w[0] - 1
    vp = compose(a, z, N)
    t = [acb(0)] * N
    for n in range(N):
        t[n] = D * vp[n] / D ** n
    t[0] += C - CB
    return t


def S_series(N):
    q = phi_series(N)
    qi = reversion(q, N)
    t = tau_series(N)
    comp1 = compose(t, qi, N)
    return compose(q, comp1, N)


def horner(coeffs, x):
    p = coeffs[-1]
    for k in range(len(coeffs) - 2, -1, -1):
        p = p * x + coeffs[k]
    return p
