"""Complex balls with outward-rounded float arithmetic (guard 1e-13 relative).

A ball is (x, y, r), meaning the closed disk of centre x+iy and radius r.
Every operation adds a guard well above the accumulated IEEE rounding, so
the enclosures are rigorous up to the documented guard.
"""
import math

INF = math.inf
GUARD = 1e-13


def _inflate(x, y, r):
    return (x, y, r + GUARD * (abs(x) + abs(y) + abs(r)) + 1e-300)


def add(a, b):
    x = a[0] + b[0]
    y = a[1] + b[1]
    r = a[2] + b[2]
    return _inflate(x, y, r)


def sub(a, b):
    x = a[0] - b[0]
    y = a[1] - b[1]
    r = a[2] + b[2]
    return _inflate(x, y, r)


def mul(a, b):
    ax, ay, ar = a
    bx, by, br = b
    x = ax * bx - ay * by
    y = ax * by + ay * bx
    ma = math.hypot(ax, ay) + ar
    mb = math.hypot(bx, by) + br
    r = ma * br + mb * ar + ar * br
    return _inflate(x, y, r)


def square(a):
    return mul(a, a)


def cube(a):
    """z^3 with the mean-value radius 3(|a|+r)^2 r (tighter than mul thrice)."""
    ax, ay, ar = a
    # centre
    x = ax * ax * ax - 3 * ax * ay * ay
    y = 3 * ax * ax * ay - ay * ay * ay
    m = math.hypot(ax, ay) + ar
    r = 3 * m * m * ar
    return _inflate(x, y, r)


def scale(a, s):
    return _inflate(a[0] * s, a[1] * s, a[2] * abs(s))


def shift(a, z):
    return _inflate(a[0] + z.real, a[1] + z.imag, a[2])


def absmin(a):
    return max(0.0, math.hypot(a[0], a[1]) - a[2])


def absmax(a):
    return math.hypot(a[0], a[1]) + a[2]


def sqrt_pair(a):
    """Return the two balls B(+-s, d) covering all square roots of points of a."""
    m = math.hypot(a[0], a[1])
    if a[2] >= m:
        return None
    s = complex(a[0], a[1]) ** 0.5
    d = a[2] / (2 * math.sqrt(m - a[2])) * (1 + 1e-12) + 1e-300
    return (s.real, s.imag, d), (-s.real, -s.imag, d)


def ball(x, y, r):
    return _inflate(x, y, r)
