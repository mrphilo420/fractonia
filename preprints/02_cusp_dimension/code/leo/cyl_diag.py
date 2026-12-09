"""Diagnostic for the LEO note: Euclidean diameters of the three-petal cylinders.

For a finite word w = (k_0,...,k_{m-1}) the cylinder is
    P_w = psi_{k_0} o ... o psi_{k_{m-1}}(K),   psi_k(w) = omega^k (w-c_M)^(2/3).
K is approximated by the depth-N backward tree of 0.  For a word of length m the
cylinder is approximated by psi_w(T_{N-m}); psi_w is Holder-2/3, so the error is
O(covrad^(2/3)) and is irrelevant for the decay rate reported here.

This is a consistency check for the proof in
_untracked/docs/research/LEO-THREE-PETAL-2026-12-07.md.  It is not used as an
input to the proof.
"""
import itertools

import numpy as np

C = 1.5 - (3 * np.sqrt(3) / 2) * 1j
OM = np.exp(2j * np.pi / 3)
RHO = abs(2.0 / (3 * np.sqrt(3)))


def tree(depth):
    """Depth-`depth` backward tree of 0 (only the last level)."""
    pts = np.array([0j])
    for _ in range(depth):
        base = (pts - C) ** (2.0 / 3.0)
        pts = np.concatenate([base, OM * base, OM * OM * base])
    return pts


def apply_word(word, pts):
    x = pts
    for k in reversed(word):
        x = (OM ** k) * (x - C) ** (2.0 / 3.0)
    return x


def diam(word, levels, N):
    m = len(word)
    x = apply_word(word, levels[N - m])
    x = x[np.isfinite(x)]
    return 2 * np.max(np.abs(x - x.mean())) if len(x) else np.nan


def main():
    N = 13
    levels = {d: tree(d) for d in range(N + 1)}
    T = levels[N]
    print(f"tree depth {N}, {len(T)} points")

    print("\nfixed words (length m), diam(P_w):")
    print(f"{'word':<18}{'m':>3}{'diam':>12}{'diam/rho^m':>12}")
    for m in range(1, N):
        for name, w in (
            (f"0^{m}", (0,) * m),
            (f"1^{m}", (1,) * m),
            (f"2^{m}", (2,) * m),
            (f"2 0^{m-1}", (2,) + (0,) * (m - 1)),
            (f"0 2^{m-1}", (0,) + (2,) * (m - 1)),
        ):
            d = diam(w, levels, N)
            print(f"{name:<18}{m:>3}{d:>12.4e}{d / RHO ** m:>12.2f}")

    print("\nmax diameter over all words of length m:")
    best = []
    for m in range(1, 9):
        worst = max(
            ((diam(w, levels, N), w) for w in itertools.product((0, 1, 2), repeat=m)),
            key=lambda t: t[0],
        )
        best.append(worst[0])
        print(f"  m={m}: max diam={worst[0]:.4e} at {worst[1]}")

    print("\nratios of consecutive maxima:")
    for m in range(1, len(best)):
        print(f"  m={m}->{m+1}: {best[m] / best[m-1]:.4f}")


if __name__ == "__main__":
    main()
