"""Audit: minimum escape margin over all excluded cells of the two covers.

margin = |w| - r*D - R_esc at the step where a branch is pruned.  A large
minimum margin means the double-precision orbit (error ~1e-16*D) is far
from the decision boundary.
"""
import math

import numpy as np

import esc2

C = esc2.C
CB = esc2.CB
RESC = esc2.RESC
GUARD = 1.0000002


def escape_margin(x0, y0, r, maxdepth=40, maxfront=400):
    """Return (excluded, min_margin) with min_margin over pruned branches."""
    frontier = [(complex(x0, y0), 1.0)]
    mm = 1e9
    for d in range(maxdepth):
        new = []
        for (z, D) in frontier:
            rad = r * D * GUARD
            az = abs(z)
            if az <= rad:
                new.append((z, D))
                continue
            Dn = D * 1.5 * math.sqrt(az + rad) * GUARD
            if az - rad > RESC:
                mm = min(mm, az - rad - RESC)
                continue
            for w in (C + z ** 1.5, C - (z ** 1.5)):
                m = abs(w) - r * Dn - RESC
                if m > 0:
                    mm = min(mm, m)
                    continue
                new.append((w, Dn))
        if not new:
            return True, mm
        if len(new) > maxfront:
            return False, mm
        frontier = new
    return False, mm


def main():
    # M2 cover cells: regenerate cheaply and collect excluded margins
    h = 0.002
    rc = h / math.sqrt(2)
    n = int(math.ceil(0.95 / h)) + 2
    margins = []
    t0 = 0
    for i in range(-n, n + 1):
        x = CB.real + i * h
        for j in range(-n, n + 1):
            y = CB.imag + j * h
            if math.hypot(x - CB.real, y - CB.imag) > 0.95 + rc:
                continue
            ex, m = escape_margin(x, y, rc)
            if ex:
                margins.append(m)
            t0 += 1
    margins = np.array(margins)
    print(f"M2 excluded cells: {len(margins)} / {t0}")
    print(f"  min escape margin  = {margins.min():.3e}")
    print(f"  p0.1% margin       = {np.quantile(margins,0.001):.3e}")

    # M4
    from m4_certify import in_lens, R0
    h = 0.005
    rc = h / math.sqrt(2)
    n = int(math.ceil(2 * 3.48 / h)) + 2
    margins = []
    t0 = 0
    for i in range(-n, n + 1):
        x = i * h
        for j in range(-n, n + 1):
            y = j * h
            if not in_lens(x, y, pad=rc):
                continue
            if math.hypot(x - C.real, y - C.imag) < R0 - rc:
                continue
            ex, m = escape_margin(x, y, rc)
            if ex:
                margins.append(m)
            t0 += 1
    margins = np.array(margins)
    print(f"M4 excluded cells: {len(margins)} / {t0}")
    print(f"  min escape margin  = {margins.min():.3e}")
    print(f"  p0.1% margin       = {np.quantile(margins,0.001):.3e}")


if __name__ == "__main__":
    main()
