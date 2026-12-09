"""Grid cover of K in an annulus around cbar, using the escape test.

Each grid cell is covered by the ball of radius h/sqrt(2) at its centre.
Cells not excluded are retained (they form a rigorous cover of K).
"""
import math
import sys
import time

import esc2

CB = esc2.CB


def grid_cover(r_in, r_out, h, maxdepth=40):
    n = int(math.ceil(2 * r_out / h))
    cells = []
    t0 = time.time()
    tested = 0
    for i in range(-n, n + 1):
        x = CB.real + i * h
        for j in range(-n, n + 1):
            y = CB.imag + j * h
            rr = math.hypot(x - CB.real, y - CB.imag)
            if rr < r_in - h or rr > r_out:
                continue
            tested += 1
            ex, d = esc2.escape_ball(x, y, h / math.sqrt(2), maxdepth=maxdepth)
            if not ex:
                cells.append((x, y))
    print(f"h={h} tested={tested} kept={len(cells)} "
          f"time={time.time()-t0:.1f}s")
    return cells


if __name__ == "__main__":
    for h in [0.002, 0.001, 0.0005]:
        cells = grid_cover(0.018, 0.055, h)
        rad = [math.hypot(x - CB.real, y - CB.imag) for x, y in cells]
        if rad:
            print(f"   kept radius range [{min(rad):.4f},{max(rad):.4f}]")
