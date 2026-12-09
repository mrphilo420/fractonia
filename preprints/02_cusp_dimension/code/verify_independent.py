#!/usr/bin/env python3
r"""
Independent check of the finite inequalities used in the v8 Glynn
certificates.  This is deliberately a second implementation, using
mpmath.iv rather than python-flint/Arb, so that a failure of one interval
backend does not silently certify the other.

Covered:
  * c_M^3 = -27 and |c_M| = 3;
  * the escape-radius inequalities at 3.4735 and 3.48;
  * |w_-| = 3 sqrt(7) > 3.5 and the repelling multiplier 3 sqrt(3)/2 > 1;
  * the sector-separation angles of Lemma 5.1(3);
  * the logarithmic upper bound 0.9116;
  * the conditional Dinh--Sibony lower bound 1.0686.

Not covered here: the two-dimensional disk subdivisions for F_t and
L_t h/h.  Those require a separate complex-interval implementation.
"""
from mpmath import iv

iv.dps = 60
PASS = []


def positive(name, value):
    assert value > 0, f"{name}: expected positive, got {value}"
    PASS.append(name)
    print(f"  {name}: > 0  [ok]")


def below(name, value, bound):
    assert value < iv.mpf(bound), f"{name}: {value} !< {bound}"
    PASS.append(name)
    print(f"  {name}: {value} < {bound}  [ok]")


def above(name, value, bound):
    assert value > iv.mpf(bound), f"{name}: {value} !> {bound}"
    PASS.append(name)
    print(f"  {name}: {value} > {bound}  [ok]")


def I(s):
    return iv.mpf(str(s))


print("=" * 72)
print("INDEPENDENT mpmath.iv CHECK OF THE FINITE v8 INEQUALITIES")
print("=" * 72)

print("\n1. c_M and the postcritical triad")
cM = iv.mpc(I("1.5"), -I("1.5") * iv.sqrt(3))
cube = cM * cM * cM
assert cube.real.a <= -27 <= cube.real.b, cube
assert cube.imag.a <= 0 <= cube.imag.b, cube
print(f"  c_M^3 = {cube} contains -27  [ok]")
assert abs(cM).a <= 3 <= abs(cM).b, abs(cM)
print(f"  |c_M| = {abs(cM)} contains 3  [ok]")
w_minus = iv.mpc(I("1.5"), -I("4.5") * iv.sqrt(3))
assert abs(w_minus) > I("3.5")
print(f"  |w_-| = |2c_M - conj(c_M)| = {abs(w_minus)} > 3.5  [ok]")

print("\n2. Escape radius")
# phi_3(r) = r^(3/2) - r - 3 is increasing past its minimum; phi_3(3.4735)>0
r1 = I("3.4735")
phi1 = r1 * iv.sqrt(r1) - r1 - 3
assert phi1 > 0
print(f"  phi_3(3.4735) = {phi1} > 0  [ok]")
r2 = I("3.48")
phi2 = r2 * iv.sqrt(r2) - r2 - 3
assert phi2 > 0
print(f"  phi_3(3.48) = {phi2} > 0  [ok]")
# The escape root R satisfies R < 3.4735 < 3.5.
assert r1 < I("3.5")
print("  3.4735 < 3.5  [ok]")

print("\n3. Repelling multiplier")
mult = I("1.5") * iv.sqrt(3)
assert mult > 1
print(f"  3 sqrt(3)/2 = {mult} > 1  [ok]")

print("\n4. Sector-separation angles")
for a_str, b_str, cap_str in [
    ("3.492", "3.503", "89.7957"),
    ("3.49", "3.505", "89.7214"),
]:
    a, b = I(a_str), I(b_str)
    r_cor = iv.sqrt((a * a + b * b) / 2 - 9)
    q = (b * b - a * a) / (12 * r_cor)
    phi = iv.atan2(iv.sqrt(1 - q * q), q)
    deg = phi * 180 / iv.pi
    assert deg < iv.mpf(cap_str), (a_str, b_str, deg)
    print(f"  (a,b)=({a_str},{b_str}): |phi| <= {deg} < {cap_str}  [ok]")

print("\n5. Logarithmic upper bound")
R_log = I("2.90")
ub = iv.log(2) / iv.log(I("1.5") * iv.power(R_log, I("1") / 3))
below("log 2 / log(1.5 * 2.90^(1/3))", ub, "0.9116")

print("\n6. Conditional Dinh--Sibony lower bound")
R_ds = I("3.4735")
lb = iv.log(3) / iv.log(I("1.5") * iv.sqrt(R_ds))
above("log 3 / log(1.5 * sqrt(3.4735))", lb, "1.0686")

print("\n" + "=" * 72)
print("INDEPENDENT CHECK PASS")
print("=" * 72)
