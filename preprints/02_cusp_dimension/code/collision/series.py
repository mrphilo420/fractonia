"""Power-series tools for the local model at c_M.

Series are lists of mpmath complex numbers, index = power.

Conventions (all at cbar):
  d      = cbar - c = 3 sqrt3 i
  g(x)   = psi_0(cbar+x) - cbar = cbar[(1+x/d)^{2/3} - 1]
  phi    = Koenigs coordinate, phi(g(x)) = mu phi(x), phi(x) = x + O(x^2)
  tau    = psi_2^{-1} sigma psi_2 = c + d (1 - h(u))^{3/2}, u = x/d,
           h(u) = (1+u)^{2/3} - 1
  S      = phi tau phi^{-1}
"""
import mpmath as mp

mp.mp.dps = 70

SQ3 = mp.sqrt(3)
C = mp.mpc(mp.mpf(3) / 2, -3 * SQ3 / 2)
CB = mp.mpc(mp.mpf(3) / 2, 3 * SQ3 / 2)
D = CB - C                       # = 3 sqrt3 i
OM = mp.expjpi(mp.mpf(2) / 3)
MU = 2 / (3 * SQ3) * mp.expjpi(-mp.mpf(1) / 6)


def binom_series(alpha, N):
    """coefficients of (1+u)^alpha, u^0..u^N."""
    a = [mp.mpc(1)]
    for n in range(1, N + 1):
        a.append(a[-1] * (alpha - (n - 1)) / n)
    return a


def mul(f, g, N):
    r = [mp.mpc(0)] * N
    for i, fi in enumerate(f[:N]):
        if fi == 0:
            continue
        for j, gj in enumerate(g[: N - i]):
            if gj != 0:
                r[i + j] += fi * gj
    return r


def add(f, g, N):
    r = [mp.mpc(0)] * N
    for i in range(N):
        r[i] = (f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0)
    return r


def scale(f, a, N):
    return [a * (f[i] if i < len(f) else 0) for i in range(N)]


def compose(f, g, N):
    """f o g, g[0] = 0."""
    assert abs(g[0]) < mp.mpf("1e-40")
    # powers of g
    res = [mp.mpc(0)] * N
    P = [mp.mpc(0)] * N
    P[0] = mp.mpc(1)
    for k in range(min(len(f), N)):
        if f[k] != 0:
            for i in range(N):
                res[i] += f[k] * P[i]
        if k + 1 < N:
            P = mul(P, g, N)
    return res


def shift_series(coeffs, x0, N):
    """Taylor coefficients at x0 of a function given by its series at 0.
    Returns h(y) = f(x0+y)."""
    # f(x0+y) = sum_n c_n (x0+y)^n
    res = [mp.mpc(0)] * N
    # powers of (x0+y): (x0+y)^n = sum_j C(n,j) x0^{n-j} y^j
    # accumulate
    for n, cn in enumerate(coeffs[:N]):
        if cn == 0:
            continue
        # binomial row
        b = mp.mpc(1)
        for j in range(n + 1):
            if j < N:
                res[j] += cn * b * x0 ** (n - j)
            b = b * (n - j) / (j + 1)
    return res


def reversion(f, N):
    """g with f(g(x)) = x, f(0)=0, f'(0)!=0."""
    assert abs(f[1]) > 0
    # f(t) = f1 * t * q(t), q(0)=1
    q = [mp.mpc(0)] * N
    q[0] = mp.mpc(1)
    for i in range(1, N):
        q[i] = f[i + 1] / f[1] if i + 1 < len(f) else mp.mpc(0)
    inv = [mp.mpc(0)] * N
    inv[0] = 1 / q[0]
    # 1/q
    for n in range(1, N):
        s = mp.mpc(0)
        for k in range(1, n + 1):
            s += q[k] * inv[n - k]
        inv[n] = -s / q[0]
    # h(t) = t/f(t) = inv(t)/f1 ; h(t)^n to order n-1
    h = [x / f[1] for x in inv]
    g = [mp.mpc(0)] * N
    P = [mp.mpc(0)] * N
    P[0] = mp.mpc(1)
    for n in range(1, N):
        P = mul(P, h, N)  # h^n
        g[n] = P[n - 1] / n
    return g


def psi0_series(N):
    b = binom_series(mp.mpf(2) / 3, N)
    # g(x) = cbar * ( (1+x/d)^{2/3} - 1 )
    g = [mp.mpc(0)] * N
    for n in range(1, N):
        g[n] = CB * b[n] / D**n
    return g


def phi_series(N):
    """coefficients of phi by the recursion phi o g = mu phi, phi'(0)=1."""
    g = psi0_series(N)
    # powers of g : P[k] = g^k truncated
    P = [[mp.mpc(0)] * N for _ in range(N)]
    P[1] = g[:N]
    for k in range(2, N):
        P[k] = mul(P[k - 1], g, N)
    q = [mp.mpc(0)] * N
    q[1] = mp.mpc(1)
    for n in range(2, N):
        s = mp.mpc(0)
        for k in range(1, n):
            s += q[k] * P[k][n]
        q[n] = -s / (g[1] ** n - MU)
    return q


def tau_series(N):
    """tau(cbar+x) = c + d(1-h(u))^{3/2}, u=x/d, h=(1+u)^{2/3}-1."""
    b = binom_series(mp.mpf(2) / 3, N)     # (1+u)^{2/3}
    # 1 - h = 2 - (1+u)^{2/3}
    w = [mp.mpc(0)] * N
    w[0] = 2 - b[0]
    for n in range(1, N):
        w[n] = -b[n]
    # v^{3/2} with v = w = 1 + (w-1)
    a = binom_series(mp.mpf(3) / 2, N)
    z = [w[n] if n else mp.mpc(0) for n in range(N)]
    z[0] = w[0] - 1
    vp = compose(a, z, N)
    # tau = c + d * vp(u), u = x/d
    t = [mp.mpc(0)] * N
    for n in range(N):
        t[n] = D * vp[n] / D**n
    t[0] += C - CB
    return t


def S_series(N):
    q = phi_series(N)
    qi = reversion(q, N)
    t = tau_series(N)
    # tau in coordinates x = w - cbar ; S = phi o tau o phi^{-1}
    # phi is the series at cbar, phi(0)=0
    comp1 = compose(t, qi, N)   # tau o phi^{-1} : maps z -> x -> tau(x)
    S = compose(q, comp1, N)
    return S


if __name__ == "__main__":
    N = 60
    import time
    t0 = time.time()
    q = phi_series(N)
    print("phi series time", time.time() - t0)
    print("phi'(0) =", mp.nstr(q[1], 20))
    for n in range(2, 8):
        print(f"  phi_{n} =", mp.nstr(q[n], 12))
    # check phi(g(x)) = mu phi(x) to order N
    g = psi0_series(N)
    lhs = compose(q, g, N)
    rhs = [MU * q[n] for n in range(N)]
    err = max(abs(lhs[n] - rhs[n]) for n in range(2, N))
    print("functional equation max coeff error:", mp.nstr(err, 5))
    t0 = time.time()
    S = S_series(N)
    print("S series time", time.time() - t0)
    print("S coefficients:")
    for n in range(0, 8):
        print(f"  S_{n} =", mp.nstr(S[n], 15))
    # check S(S(x)) = x
    SS = compose(S, S, N)
    err = max(abs(SS[n] - (1 if n == 1 else 0)) for n in range(0, N))
    print("S o S = id, max coeff error:", mp.nstr(err, 5))
    # check S = phi tau phi^{-1} consistent with numeric S(z)
    print("\nS(0.05) from series:", mp.nstr(sum(S[n] * mp.mpf("0.05") ** n for n in range(N)), 20))
