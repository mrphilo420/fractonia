#!/usr/bin/env python3
"""Arb certificate: every c in T_{11,2} has a unique bounded critical orbit.

For each of the 90 parameters c (9 roots for each omega in mu_11^*), the
sibling s=c(2-omega) is shown to escape within two iterations through a
parameter-dependent disk B(0,R_+) with R_esc(|c|) < R_+.  The two-step
check is exhaustive over both branches at each step.
"""
from flint import acb, arb, ctx

ctx.dps = 100
p = 11
half = acb(p) / 2
params = []
for k in range(1, p):
    w = acb.exp(2j * acb.pi() * k / p)
    base = (w - 1) ** 2
    c0 = base ** (acb(2) / (p - 2))
    for m in range(p - 2):
        params.append((c0 * acb.exp(2j * acb.pi() * m / (p - 2)), w))

for i in range(len(params)):
    for j in range(i):
        if not (abs(params[i][0] - params[j][0]) > arb('1e-20')):
            raise SystemExit(f"parameter collision: {i}, {j}")

count = 0
min_escape_gap = None
min_image_gap = None
worst = None
for c, w in params:
    ac = abs(c)
    acf = float(ac.mid())
    lo, hi = 1.0, max(2.0, acf + 2.0)
    while hi ** 5.5 - hi - acf <= 0:
        hi *= 2.0
    for _ in range(120):
        mid = (lo + hi) / 2.0
        if mid ** 5.5 - mid - acf > 0:
            hi = mid
        else:
            lo = mid
    Rplus = arb(str(hi + 0.01))
    escape_gap = Rplus ** arb('5.5') - Rplus - ac
    if not (escape_gap > 0):
        raise SystemExit(f"escape-radius certificate failed: {escape_gap}")
    if min_escape_gap is None or escape_gap < min_escape_gap:
        min_escape_gap = escape_gap

    s = c * (2 - w)
    v = s ** half
    for u in (c + v, c - v):
        if abs(u) > Rplus:
            gap = abs(u) - Rplus
            if min_image_gap is None or gap < min_image_gap:
                min_image_gap = gap
                worst = (abs(c), abs(s), abs(u))
            continue
        vv = u ** half
        for z in (c + vv, c - vv):
            if not (abs(z) > Rplus):
                raise SystemExit(
                    f"two-step certificate failed: |c|={ac}, |s|={abs(s)}, |u|={abs(u)}, |z|={abs(z)}, R+={Rplus}"
                )
            gap = abs(z) - Rplus
            if min_image_gap is None or gap < min_image_gap:
                min_image_gap = gap
                worst = (abs(c), abs(s), abs(z))
    count += 1

print(f"p={p}: checked {count} distinct parameters in T_{{11,2}}")
print(f"minimum escape-radius gap: {min_escape_gap}")
print(f"minimum two-step image margin: {min_image_gap}")
print(f"worst parameter: |c|={worst[0]}, |s|={worst[1]}, |image|={worst[2]}")
print("PASS: every sibling orbit escapes within two steps; 0 has a unique bounded orbit.")
