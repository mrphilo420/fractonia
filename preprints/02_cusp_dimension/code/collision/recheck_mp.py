"""Re-check the smallest-margin escape decisions with mpmath at 50 digits.

The double-precision test uses a guard 2e-7; here the same orbit is recomputed
at 50 digits.  Positivity of the margin confirms that the guarded float
decision was not a rounding artifact.  Covers both the M2 and the M4 covers.
"""
import math

import mpmath as mp

mp.mp.dps = 50

C = mp.mpc(mp.mpf(3) / 2, -3 * mp.sqrt(3) / 2)
CB = mp.mpc(mp.mpf(3) / 2, 3 * mp.sqrt(3) / 2)
RESC = mp.mpf("3.4734020218")


def escape_mp(x0, y0, r, maxdepth=40, maxfront=400):
    z0 = mp.mpc(x0, y0)
    frontier = [(z0, mp.mpf(1))]
    mm = mp.mpf(10) ** 30
    for d in range(maxdepth):
        new = []
        for (z, D) in frontier:
            rad = r * D
            az = abs(z)
            if az <= rad:
                new.append((z, D))
                continue
            Dn = D * mp.mpf("1.5") * mp.sqrt(az + rad)
            if az - rad > RESC:
                mm = min(mm, az - rad - RESC)
                continue
            u = z ** 3
            s = mp.sqrt(u) if u != 0 else mp.mpc(0)
            for w in (C + s, C - s):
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


def check_m2():
    import audit_margins as AM
    h = 0.002
    rc = h / math.sqrt(2)
    n = int(math.ceil(0.95 / h)) + 2
    worst = []
    for i in range(-n, n + 1):
        x = AM.CB.real + i * h
        for j in range(-n, n + 1):
            y = AM.CB.imag + j * h
            if math.hypot(x - AM.CB.real, y - AM.CB.imag) > 0.95 + rc:
                continue
            ex, m = AM.escape_margin(x, y, rc)
            if ex and m < 1e-5:
                worst.append((m, x, y, rc))
    worst.sort()
    bad = 0
    for (m, x, y, r) in worst[:40]:
        ex, mm = escape_mp(x, y, r)
        if not ex or mm <= 0:
            bad += 1
            print("  M2 FAIL", x, y, m, mm)
    print(f"M2 mpmath re-check: {len(worst[:40])-bad}/{len(worst[:40])} "
          f"confirmed, {bad} failures")


def check_m4():
    import audit_margins as AM
    from m4_certify import in_lens, R0
    h = 0.005
    rc = h / math.sqrt(2)
    n = int(math.ceil(2 * 3.48 / h)) + 2
    worst = []
    for i in range(-n, n + 1):
        x = i * h
        for j in range(-n, n + 1):
            y = j * h
            if not in_lens(x, y, pad=rc):
                continue
            if math.hypot(x - AM.C.real, y - AM.C.imag) < R0 - rc:
                continue
            ex, m = AM.escape_margin(x, y, rc)
            if ex and m < 1e-5:
                worst.append((m, x, y, rc))
    worst.sort()
    bad = 0
    for (m, x, y, r) in worst[:40]:
        ex, mm = escape_mp(x, y, r)
        if not ex or mm <= 0:
            bad += 1
            print("  M4 FAIL", x, y, m, mm)
    print(f"M4 mpmath re-check: {len(worst[:40])-bad}/{len(worst[:40])} "
          f"confirmed, {bad} failures")


def main():
    check_m2()
    check_m4()


if __name__ == "__main__":
    main()
