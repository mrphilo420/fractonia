"""Escape test for a ball B(z0,r) using the point orbit plus a derivative bound.

Along a branch composition, im f^n(B(z0,r)) is contained in B(z_n, r D_n),
where D_0=1 and D_{n+1} = D_n * (3/2) * sqrt(|z_n| + r D_n), provided the
intermediate balls avoid 0.  If |z_n| - r D_n > R_esc the ball escapes.
"""
import math

C = 1.5 - (3 * math.sqrt(3) / 2) * 1j
CB = 1.5 + (3 * math.sqrt(3) / 2) * 1j
RESC = 3.4734020218
GUARD = 1.0000002


def branches(z):
    u = z * z * z
    if u == 0:
        return None
    s = u ** 0.5
    return (C + s, C - s)


def escape_ball(x0, y0, r, maxdepth=40, resc=RESC, maxfront=400):
    frontier = [(complex(x0, y0), 1.0)]
    for d in range(maxdepth):
        new = []
        for (z, D) in frontier:
            rad = r * D * GUARD
            az = abs(z)
            if az <= rad:
                # preimage ball contains 0: not univalent, keep (conservative)
                new.append((z, D))
                continue
            Dn = D * 1.5 * math.sqrt(az + rad) * GUARD
            if az - rad > resc:
                continue          # already outside the escape disk
            for w in branches(z):
                if abs(w) - r * Dn > resc:
                    continue      # this branch escapes
                new.append((w, Dn))
        if not new:
            return True, d
        if len(new) > maxfront:
            return False, d
        frontier = new
    return False, maxdepth


if __name__ == "__main__":
    import time
    tests = [(0.03, 0.0), (0.0, 0.03), (-0.02, 0.02), (0.05, 0.0),
             (0.2, 0.0), (0.5, 0.0), (0.0, 0.0), (1.0, 1.0), (0.001, 0.0),
             (0.01, 0.0), (0.02, 0.0), (0.04, 0.0)]
    t0 = time.time()
    for (dx, dy) in tests:
        ex, d = escape_ball(CB.real + dx, CB.imag + dy, 0.0007)
        print(f"offset ({dx:+.3f},{dy:+.3f}) excluded={ex} depth={d}")
    print("elapsed", time.time() - t0)
