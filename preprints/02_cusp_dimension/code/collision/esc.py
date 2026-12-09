"""Escape test with complex balls (rigorous outward arithmetic).

z in K  ==>  some forward branch stays in the closed disk B(0,R_esc).
A ball is excluded iff every forward branch of every point escapes.
"""
import math

import cball as cb

C = 1.5 - (3 * math.sqrt(3) / 2) * 1j
CB = 1.5 + (3 * math.sqrt(3) / 2) * 1j
RESC = 3.4734020218


def escape(ball, maxdepth=60, resc=RESC, maxfront=5000):
    """Return (excluded, depth)."""
    frontier = [ball]
    for d in range(maxdepth):
        new = []
        for b in frontier:
            u = cb.cube(b)
            if cb.absmin(u) <= 0.0:
                return False, d
            roots = cb.sqrt_pair(u)
            if roots is None:
                return False, d
            for s in roots:
                w = cb.ball(C.real + s[0], C.imag + s[1], s[2])
                if cb.absmin(w) <= resc:
                    new.append(w)
        if not new:
            return True, d
        if len(new) > maxfront:
            return False, d
        frontier = new
    return False, maxdepth


if __name__ == "__main__":
    import time
    tests = [(0.03, 0.0), (0.0, 0.03), (-0.02, 0.02), (0.05, 0.0),
             (0.2, 0.0), (0.5, 0.0), (0.0, 0.0), (1.0, 1.0), (0.001, 0.0)]
    t0 = time.time()
    for (dx, dy) in tests:
        Z = cb.ball(CB.real + dx, CB.imag + dy, 0.0007)
        ex, d = escape(Z)
        print(f"offset ({dx:+.3f},{dy:+.3f}) excluded={ex} depth={d}")
    print("elapsed", time.time() - t0)
