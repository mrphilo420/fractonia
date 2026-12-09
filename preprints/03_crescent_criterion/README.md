# Reflection crescents and a rational spectral criterion for unicritical correspondences

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 7 December 2026  
**Version:** 1.4 (7 December 2026)  
**Pages:** 17  
**Files:** `manuscript.pdf`, `manuscript.tex`, `code/`

## Abstract

For coprime integers \(p>q\ge2\), consider the \((p,q)\)-unicritical
correspondence \((w-c)^q=z^p\). We prove a universal reflection-crescent
theorem: the \(q-1\) sibling escape disks carve a sector of opening
\(2\pi/q\), on which the \(p\) inverse branches are holomorphic and univalent
and have pairwise disjoint images of angular width \(2\pi/p\). We also prove
the two-bite reduction: for \(q\ge3\), only the two extreme sibling disks
\(b_1,b_{q-1}\) bound the component containing \(0\) (Theorem 2.4). We reduce
dimension lower bounds to a finite graph-directed spectral criterion: a
positive vector \(v\) with \(B(s)v>v\) forces \(\dim_H K_c\ge s\).

As an application, at \((p,q)=(4,3)\) and \(c=-8\) we prove
\[
  1.20\le \dim_H K_{-8}=\dim_H J_{-8}\le 1.96<2,
  \qquad
  \mathcal L^2(K_{-8})=0.
\]
Both bounds are exact-rational: the lower bound is a \(3\times3\)
Collatz--Wielandt certificate for the two-cylinder graph, and the upper bound
is a rational quadtree for the cone-metric transfer operator. The implication
from the transfer inequality to area zero and the dimension bound is proved
here (Theorems 2.12--2.13). For comparison, on the \((3,2)\) lune a direct
composition-IFS (Moran) test---distinct from the two-cylinder criterion---needs
only \(8\) words for \(\dim_H K_{c_M}>1.01\) and \(39\) words for \(>1.1\)
at the \((3,2)\) parameter. For the \((4,3)\) bounds, Arb is used only as a
test cross-check.

## Status

Preprint. The two-bite identity, the crescent criterion, the two-cylinder
spectral criterion, the cone-metric upper-bound theorems, and the exact-rational
\((4,3)\) certificates are complete. Section 2.6 adds a direct Moran comparison
at the \((3,2)\) parameter: 8 words prove \(>1.01\) and 39 words prove \(>1.1\)
on the lune \(X\), by a scalar composition-IFS sum rather than the
two-cylinder matrix. The two-bite identity and the branch-image
disjointness are also formalized in the Lean 4 artifact
(`Dimension/VoronoiCrescentPQ.lean`; 55 source files: 42 content modules,
four standalone modules, and eight `Transversality/` modules). The audited
declarations use `[propext, Classical.choice, Quot.sound]`. The upper-bound theorem and its path-lifting/detour step are proved in this
paper. The other external inputs are the standard mass-distribution principle,
the Mauldin--Urbański formula, and Siqueira's Misiurewicz theorem (2025b) for
\(J=K\).

## Revision 1.4 (7 December 2026)

- New Section 2.6: a direct composition-IFS (Moran) comparison at the
  \((3,2)\) parameter. The 8-word family proves \(>1.01\) and the 39-word
  family proves \(>1.1\) on the lune \(X\), by the scalar sum
  \(\sum b_w^t>1\). Section 2.6 states explicitly that this
  is not an instance of the two-cylinder spectral criterion.
- Added the Mauldin--Urbański reference and the included Route 2 report; updated the Lean 4
  artifact citation to 55 source files.
- The \((4,3)\) exact-rational certificates are unchanged; all three
  verifiers still pass.

## Build

```sh
latexmk -pdf -interaction=nonstopmode manuscript.tex
```

## Verification

The ancillary directory `code/` contains the standard-library Python verifiers:

- `certify_43_rational.py` — the \(3\times3\) Collatz--Wielandt lower bound;
- `certify_43_rational_geometry.py` — the rational boundary cover and
  \(S_{i,j}\) bounds; floating point is used only to seed integer searches,
  and every acceptance comparison is an exact `Fraction`;
- `certify_43_cone_rational.py` — the rational cone-metric quadtree for
  \((t,\gamma)=(2,39/40)\) and \((49/25,499/500)\);
- the `.txt` transcripts and the independent audit report.

Run all three from this directory:

```sh
python3 code/certify_43_rational.py
python3 code/certify_43_rational_geometry.py
python3 code/certify_43_cone_rational.py --check
```

The first two exit \(0\) with `PASS`; the third takes about 30--40 seconds and
ends with `RESULT: PASS (both pairs, exact rational, audit complete)`.

The \((3,2)\) families of Section 2.6 are in `code/route2/` and are
certified with 128-bit Arb (`python-flint`); the derivation and transcripts
are included there.

## Citation

See `CITATION.bib`.
