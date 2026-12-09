"""Regenerate the legacy double kept sets as index arrays.

The legacy certificate did not save its kept cells.  This script reruns the
double escape test of `esc2.py` on the same grids and writes

    m2_kept_ij_legacy.npy    (41 569 cells)
    m4_kept_ij_legacy.npy    ( 8 177 cells under the wider lens pad)

so that `recompute_refined.py` can re-derive the constants on exactly the
legacy sets with Arb distances.  This is a cross-check only; the certified
sets are the Arb ones.
"""
import math

import numpy as np

import sys
import os

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import esc2

H2 = 0.002
RC2 = H2 / math.sqrt(2)
H4 = 0.005
RC4 = H4 / math.sqrt(2)
CB = esc2.CB
C = esc2.C


def m2_set():
    n = int(math.ceil(0.95 / H2)) + 2
    kept = []
    for i in range(-n, n + 1):
        for j in range(-n, n + 1):
            if math.hypot(i * H2, j * H2) > 0.95 + RC2:
                continue
            ex, _ = esc2.escape_ball(
                float(CB.real) + i * H2, float(CB.imag) + j * H2, RC2)
            if not ex:
                kept.append((i, j))
    return kept


def m4_set():
    n = int(math.ceil(2 * 3.48 / H4)) + 2
    kept = []
    for i in range(-n, n + 1):
        for j in range(-n, n + 1):
            x, y = i * H4, j * H4
            r = math.hypot(x, y)
            if r < 2.52 - 2 * RC4 or r > 3.48 + 2 * RC4:
                continue
            ang = math.atan2(y, x)
            d = (ang + math.pi / 3 + math.pi) % (2 * math.pi) - math.pi
            if abs(d) > math.radians(30.3) + 2 * RC4 / 2.5:
                continue
            if math.hypot(x - C.real, y - C.imag) + RC4 < 0.0755:
                continue
            ex, _ = esc2.escape_ball(x, y, RC4)
            if not ex:
                kept.append((i, j))
    return kept


if __name__ == "__main__":
    m2 = m2_set()
    m4 = m4_set()
    np.save("m2_kept_ij_legacy.npy", np.array(m2, dtype=np.int32))
    np.save("m4_kept_ij_legacy.npy", np.array(m4, dtype=np.int32))
    print("m2 legacy kept", len(m2))
    print("m4 legacy kept", len(m4))
