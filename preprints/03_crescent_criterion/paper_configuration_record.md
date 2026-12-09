# Paper Configuration Record — Crescent criterion

**Title:** Reflection crescents and a rational spectral criterion for unicritical correspondences  
**Status:** PREPRINT (30 November 2026; revision 1.4, 7 December 2026)  
**Operational mode:** preprint  
**Template:** LaTeX `amsart`, 11pt

| Parameter | Value |
|---|---|
| **Topic** | Reflection crescents, angular cancellation, graph-directed spectral bounds, the exact-rational \((4,3)\) real resonance, and a direct Moran comparison at the \((3,2)\) parameter |
| **Research question / thesis** | The \(q-1\) sibling escape disks carve a sector on which the \(p\) inverse branches of \((w-c)^q=z^p\) are automatically disjoint; for the component containing 0, only the two extreme disks bite (two-bite reduction). Dimension lower bounds reduce to a finite graph-directed spectral inequality. At \((4,3)\), \(c=-8\), this gives an exact-rational proof of \(1.20\le\dim_H K_{-8}\le1.96<2\) and \(\mathcal L^2(K_{-8})=0\). |
| **Paper type** | Theoretical research note with exact-rational certification |
| **Discipline** | Complex dynamics; conformal dimension; graph-directed IFS |
| **Target journal** | *Nonlinearity* (primary); *Journal of Fractal Geometry* / *ETDS* as fallbacks |
| **Reference style** | `amsart`; manual bibliography |
| **MSC 2020** | 37F35 (primary); 37F10, 37D35, 28A78 |
| **Output format** | LaTeX `amsart`; 17 pages |
| **Co-authors** | Single author — Marco C. Mandap |
| **Funding** | No specific funding was received for this work. |
| **Body language** | EN |

## Contributions

- Universal \((q-1)\)-bite reflection-crescent theorem: the sector
  \(\mathbb H_{c,q}\) of opening \(2\pi/q\) and the exact angular cancellation
  \(\frac{q}{p}\cdot\frac{2\pi}{q}=\frac{2\pi}{p}\).
- Pairwise disjoint inverse images for every coprime \(p>q\ge2\), with no
  global non-overlap hypothesis.
- Two-bite reduction for \(q\ge3\): the \((q-1)\)-bite crescent equals the
  two-bite crescent cut by \(b_1,b_{q-1}\), so the component containing 0 is
  unchanged (Theorem 2.4).
- Finite graph-directed spectral criterion: a positive vector \(v\) with
  \(B(s)v>v\) implies \(\dim_H K_c\ge s\), stated and proved for the
  correct edge-shift graph (revision 1.2).
- Crescent criterion corollary with the explicit constants
  \(S_{i,j}\) and \(c_{i,j}=(q/p)S_{i,j}^{-(p-q)/p}\).
- Exact-rational \((4,3)\) application at \(c=-8\):
  \(1.20\le\dim_H K_{-8}=\dim_H J_{-8}\le1.96<2\) and area zero.
- Rational boundary cover and \(3\times3\) lower-bound certificate; rational
  cone-metric quadtree for the upper bound and area zero.
- Revision 1.2: the edge-shift theorem and its proof are rewritten; the
  cone-metric upper bound is split into a full area-zero theorem and a
  full dimension theorem (Theorems 2.12--2.13).
- Revision 1.3: the two-bite reduction theorem (Theorem 2.4) strengthens
  the earlier crescent inclusion.
- Revision 1.4: Section 2.6 adds a direct composition-IFS (Moran)
  comparison at the \((3,2)\) parameter. On the lune \(X\), 8 words prove
  \(\dim_H K_{c_M}>1.01\) and 39 words prove \(>1.1\). The section states explicitly that this is a scalar Moran
  sum, not an instance of the two-cylinder spectral criterion. The Lean 4
  artifact citation is updated to 55 source files (42 content modules, four standalone modules, and eight `Transversality/` modules).

## Open items

- The \((3,2)\) lower bounds of Section 2.6 are Arb-certified at 128 bits,
  not exact-rational; they are a separate trust base and do not replace the
  exact-rational \((4,3)\) certificates.
- The paper does not attempt a classification of all \((p,q)\); the spectral
  criterion is the general result.

## Build

```sh
latexmk -pdf -interaction=nonstopmode manuscript.tex
```

The verification code is in `code/` and uses only the Python standard library.
