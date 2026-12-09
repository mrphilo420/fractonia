"""Exploration of the exact local model at c_M -- M2.

Checks, with mpmath at 60 digits:
  (1) the conjugacy K near c <-> K near cbar via psi_2;
  (2) the Koenigs coordinate phi at cbar for the branch psi_0, multiplier mu;
  (3) the exact self-similarity of B = phi(K cap V);
  (4) the collision involution tau = psi_2^{-1} sigma psi_2, tau'(cbar) = -1;
  (5) the conjugated involution S = phi tau phi^{-1}: -1 = rho^6 mu^{-6}, resonance.
"""
import mpmath as mp

mp.mp.dps = 80

sqrt3 = mp.sqrt(3)
C = mp.mpc(mp.mpf(3) / 2, -3 * sqrt3 / 2)
CB = mp.mpc(mp.mpf(3) / 2, 3 * sqrt3 / 2)
OM = mp.expjpi(mp.mpf(2) / 3)  # e^{2 pi i/3}

MU = 2 / (3 * sqrt3) * mp.expjpi(-mp.mpf(1) / 6)
LAM = 1 / MU
# optimal iteration count: truncation |mu|^n versus roundoff |mu|^{-n} 10^-dps
NDPS = mp.mp.dps
NOPT = max(20, int(NDPS / (2 * abs(mp.log10(abs(MU))))))


def psi(k, w):
    return OM**k * mp.power(w - C, mp.mpf(2) / 3)


def dpsi(k, w):
    return OM**k * (mp.mpf(2) / 3) * mp.power(w - C, -mp.mpf(1) / 3)


def psi2_inv(u):
    return C + mp.power(OM * u, mp.mpf(3) / 2)


def tau(w):
    return psi2_inv(2 * C - psi(2, w))


def phi(w, n=None):
    if n is None:
        n = NOPT
    z = mp.mpc(w)
    for _ in range(n):
        z = psi(0, z)
    return (z - CB) / MU**n


def phi_d(w, n=None):
    """phi and phi' along the same iteration."""
    if n is None:
        n = NOPT
    z = mp.mpc(w)
    d = mp.mpc(1)
    for _ in range(n):
        d *= dpsi(0, z)
        z = psi(0, z)
    return (z - CB) / MU**n, d / MU**n


def phi_inv(z):
    w = CB + mp.mpc(z)
    for _ in range(40):
        f, fd = phi_d(w)
        step = (f - z) / fd
        w -= step
        if abs(step) < mp.mpf(10) ** (-(NDPS - 25)):
            break
    return w


def S(z):
    return phi(tau(phi_inv(z)))


def S_n(z, n):
    return phi(tau_n(phi_inv(z), n))


def tau_n(w, n):
    """tau_n = psi_0^{-n} tau psi_0^n."""
    for _ in range(n):
        w = psi2_inv(2 * C - psi(2, w))  # placeholder, replaced below
    return w


def psi0_inv(w):
    return C + mp.power(w, mp.mpf(3) / 2)


def tau_iter(w, n):
    z = mp.mpc(w)
    for _ in range(n):
        z = psi(0, z)
    z = tau(z)
    for _ in range(n):
        z = psi0_inv(z)
    return z


def S_of_n(z, n):
    return phi(tau_iter(phi_inv(z), n))


print("c      =", mp.nstr(C, 25))
print("cbar   =", mp.nstr(CB, 25))
print("mu     =", mp.nstr(MU, 25), " |mu| =", mp.nstr(abs(MU), 25),
      " arg(mu)/pi =", mp.nstr(mp.arg(MU) / mp.pi, 25))
print("rho    =", mp.nstr(abs(MU), 30), " rho^6 =", mp.nstr(abs(MU) ** 6, 30))
print("NOPT   =", NOPT)

# (2) functional equation phi(psi_0(w)) = mu phi(w)
print("\n[phi] functional-equation residuals (should be ~1e-40)")
for w in [CB, CB + mp.mpf("0.05"), CB + mp.mpf("0.05") * 1j,
          CB - mp.mpf("0.02"), CB + mp.mpf("0.1") * mp.expjpi(mp.mpf("1.1"))]:
    r = phi(psi(0, w)) - MU * phi(w)
    print("  w-cbar=", mp.nstr(w - CB, 6), " |res|=", mp.nstr(abs(r), 5))

print("\n[phi] normalization: phi(cbar)=", mp.nstr(abs(phi(CB)), 5),
      "  phi'(cbar)=", mp.nstr(phi_d(CB)[1], 20))

# (4) tau
print("\n[tau]")
print("  tau(cbar)-cbar =", mp.nstr(abs(tau(CB) - CB), 10))
h = mp.mpf("1e-25")
d = (tau(CB + h) - tau(CB - h)) / (2 * h)
print("  tau'(cbar) =", mp.nstr(d, 25))
print("  tau o tau = id at cbar+0.05:",
      mp.nstr(abs(tau(tau(CB + mp.mpf('0.05'))) - (CB + mp.mpf('0.05'))), 5))

# (5) S
print("\n[S] S = phi tau phi^{-1}")
for zz in [mp.mpc("0.1"), mp.mpc("0.05"), mp.mpc("0.02"), mp.mpc(0, "0.1"), mp.mpc("0.001")]:
    z0 = mp.mpc(zz)
    s = S(z0)
    print(f"  z={str(zz):>8}  S(z)={mp.nstr(s,16):>40}  S(z)/z={mp.nstr(s/z0,10)}")

print("\n  (S(z)+z)/z^2  (should be bounded, i.e. S = -z + O(z^2))")
for eps in ["0.2", "0.1", "0.05", "0.025"]:
    e = mp.mpf(eps)
    vals = []
    for th in [0, 45, 90]:
        z0 = e * mp.expjpi(mp.mpf(th) / 180)
        s = S(z0)
        vals.append((s + z0) / z0**2)
    print(f"   eps={eps:>6}:", [mp.nstr(v, 10) for v in vals])

print("\n  contraction of S_n = mu^{-n} S mu^n toward -id  (sup on |z|<=0.2)")
for n in [0, 1, 2, 3, 4, 5, 6, 8, 10, 12]:
    sup = mp.mpf(0)
    for th in range(0, 360, 15):
        z0 = mp.mpf("0.2") * mp.expjpi(mp.mpf(th) / 180)
        sn = S_of_n(z0, n)
        sup = max(sup, abs(sn + z0))
    print(f"   n={n:>2}  sup|S_n(z)+z| = {mp.nstr(sup, 8)}")
