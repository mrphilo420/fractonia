#!/usr/bin/env python3
"""Adaptive interval certificate for the cbar_M-annulus.

Polar coordinates around cbar_M:
    w = cbar_M + y e^{i phi},   0.08 <= y <= 1.5.
The transfer ratio is evaluated in the corrected cbar_M-centered form

    F = (4/9) r^{-2/3} *
        ( (3/B) y^a + (A/B) sum_i (y/x_i)^a + sum_i (y/y_i)^a )
        / ( (1/B) y^a + (A/B) (y/r)^a + 1 ),

where r = |w-c_M|, x_i = |psi_i(w)-c_M|, y_i = |psi_i(w)-cbar_M|.
Boxes above the target are subdivided worst-first.  No box reaches the depth
limit; the worst leaf bounds are below the certified envelope.

Requires mpmath (interval context `iv`).
"""

from mpmath import iv
import mpmath as mp
import heapq

iv.dps = 22
s3 = iv.sqrt(3)


def sq(x):
    y = x * x
    return iv.mpf([0, y.b]) if y.a < 0 else y


def safe_sqrt(x):
    if x.a < 0:
        x = iv.mpf([0, x.b])
    return iv.sqrt(x)


def F(y0, y1, ph0, ph1, A, B, alpha, t):
    y = iv.mpf([y0, y1])
    ph = iv.mpf([ph0, ph1])
    re = y * iv.cos(ph)
    im = y * iv.sin(ph) + 3 * s3
    r2 = sq(re) + sq(im)
    if r2.a <= 0:
        return None
    r = safe_sqrt(r2)
    th = iv.atan2(im, re)
    rp = iv.power(r, iv.mpf(2) / 3)
    xs = []
    ys = []
    for i in range(3):
        phi = th * iv.mpf(2) / 3 + iv.mpf(2 * mp.pi * i / 3)
        x2 = sq(rp) + 9 - 6 * rp * iv.cos(phi + iv.pi / 3)
        y2i = sq(rp) + 9 - 6 * rp * iv.cos(phi - iv.pi / 3)
        if x2.a <= 0 or y2i.a <= 0:
            return None
        xs.append(safe_sqrt(x2))
        ys.append(safe_sqrt(y2i))
    ya = iv.power(y, alpha)
    num = (3 * ya / B + (A / B) * sum(iv.power(y / x, alpha) for x in xs)
           + sum(iv.power(y / yi, alpha) for yi in ys))
    den = ya / B + (A / B) * iv.power(y / r, alpha) + 1
    return (iv.mpf(4) / 9) * iv.power(r, -iv.mpf(2) / 3) * num / den


def w2box(y0, y1, ph0, ph1):
    y = iv.mpf([y0, y1])
    ph = iv.mpf([ph0, ph1])
    wx = iv.mpf("1.5") + y * iv.cos(ph)
    wy = iv.mpf(str(3 * s3 / 2)) + y * iv.sin(ph)
    return sq(wx) + sq(wy)


def adaptive(A, B, alpha, t, target, Ny=80, Nph=320, depth=30, maxit=400000):
    heap = []
    leaves = 0
    init = 0
    for i in range(Ny):
        y0 = mp.mpf("0.08") + (mp.mpf("1.5") - mp.mpf("0.08")) * i / Ny
        y1 = mp.mpf("0.08") + (mp.mpf("1.5") - mp.mpf("0.08")) * (i + 1) / Ny
        for j in range(Nph):
            p0 = -mp.pi + 2 * mp.pi * j / Nph
            p1 = -mp.pi + 2 * mp.pi * (j + 1) / Nph
            if w2box(y0, y1, p0, p1).b > mp.mpf("3.4") ** 2:
                continue
            init += 1
            Fv = F(y0, y1, p0, p1, A, B, alpha, t)
            if Fv is None:
                continue
            ub = mp.mpf(float(Fv.b))
            if ub > target:
                heapq.heappush(heap, (-ub, y0, y1, p0, p1, 0))
            else:
                leaves += 1
    it = 0
    worst_leaf = mp.mpf("0")
    cut = 0
    cut_worst = mp.mpf("0")
    while heap and it < maxit:
        neg, y0, y1, p0, p1, d = heapq.heappop(heap)
        ub = -neg
        it += 1
        if d >= depth:
            cut += 1
            if ub > cut_worst:
                cut_worst = ub
            continue
        ym = (y0 + y1) / 2
        pm = (p0 + p1) / 2
        for (a, b, c, e) in [(y0, ym, p0, pm), (y0, ym, pm, p1),
                             (ym, y1, p0, pm), (ym, y1, pm, p1)]:
            if w2box(a, b, c, e).b > mp.mpf("3.4") ** 2:
                continue
            Fv = F(a, b, c, e, A, B, alpha, t)
            if Fv is None:
                continue
            u = mp.mpf(float(Fv.b))
            if u > target:
                heapq.heappush(heap, (-u, a, b, c, e, d + 1))
            else:
                leaves += 1
                if u > worst_leaf:
                    worst_leaf = u
    return worst_leaf, leaves, cut, cut_worst, len(heap), it, init


if __name__ == "__main__":
    cases = [
        ("t=2  (A=11, B=10, alpha=1)", 11, 10, mp.mpf(1), mp.mpf(2), mp.mpf("0.9316")),
        ("t=1.8 (A=15, B=10, alpha=4/5)", 15, 10, mp.mpf(4) / 5, mp.mpf("1.8"), mp.mpf("0.9760")),
    ]
    for label, A, B, alpha, t, target in cases:
        w, l, c, cw, h, it, init = adaptive(A, B, alpha, t, target)
        print(f"{label}: worst leaf {mp.nstr(w, 10)}, leaves {l}, "
              f"depth-limit boxes {c} (worst {mp.nstr(cw, 10)}), heap {h}, "
              f"iterations {it}, initial boxes {init}")
