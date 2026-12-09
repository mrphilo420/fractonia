"""M4 certificate: no collision in the lens outside D(c, r0).

Cover the lens (superset) minus D(c,r0) by grid balls, escape-test each,
then check sigma(Q_i) cap Q_j = empty for all kept pairs, where
sigma(w) = 2c - w.  A collision w, sigma(w) in K would force a kept pair
with |2c - z_i - z_j| <= r_i + r_j.
"""
import json
import math
import time

import numpy as np

import esc2

C = complex(esc2.C)
R0 = 0.0755      # M2 output (r0 = 0.07578 rounded down)
RESC = esc2.RESC
ANG = math.radians(-60.0)
HALF = math.radians(30.3)
RMIN = 2.520
RMAX = 3.480


def in_lens(x, y, pad=0.0):
    r = math.hypot(x, y)
    if r < RMIN - pad or r > RMAX + pad:
        return False
    a = math.atan2(y, x)
    d = (a - ANG + math.pi) % (2 * math.pi) - math.pi
    return abs(d) <= HALF + pad / max(r, 0.1)


def main(h=0.005):
    t0 = time.time()
    rc = h / math.sqrt(2)
    n = int(math.ceil(2 * RMAX / h)) + 2
    cells = []
    tested = 0
    for i in range(-n, n + 1):
        x = i * h
        for j in range(-n, n + 1):
            y = j * h
            if not in_lens(x, y, pad=rc):
                continue
            if math.hypot(x - C.real, y - C.imag) < R0 - rc:
                continue
            tested += 1
            ex, d = esc2.escape_ball(x, y, rc)
            if not ex:
                cells.append((x, y))
    cells = np.array(cells)
    print(f"h={h}: lens cells tested={tested} kept={len(cells)} "
          f"({time.time()-t0:.1f}s)")

    from scipy.spatial import cKDTree

    tree = cKDTree(cells)
    delta = 1e9
    arg = None
    for i in range(len(cells)):
        xi, yi = cells[i]
        mx = 2 * C.real - xi
        my = 2 * C.imag - yi
        idxs = tree.query_ball_point([mx, my], 1.0 + 2 * rc)
        for j in idxs:
            d = math.hypot(mx - cells[j][0], my - cells[j][1]) - 2 * rc
            if d < delta:
                delta = d
                arg = (i, j)
    print(f"delta_sigma = {delta:.6f}")
    if arg:
        i, j = arg
        print(f"   pair |w-c|={abs(complex(cells[i][0]-C.real, cells[i][1]-C.imag)):.5f} "
              f"|w'-c|={abs(complex(cells[j][0]-C.real, cells[j][1]-C.imag)):.5f}")
    out = dict(h=h, r0=R0, tested=tested, kept=int(len(cells)),
               delta=delta, rmin=RMIN, rmax=RMAX)
    print(json.dumps(out, indent=1))
    json.dump(out, open("m4_certificate.json", "w"), indent=1)
    np.save("m4_cells.npy", cells)


if __name__ == "__main__":
    main()
