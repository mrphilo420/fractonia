# Preprints

| # | directory | title | pages |
|---|---|---|---|
| 01 | [`01_misiurewicz_32/`](01_misiurewicz_32/) | Explicit minimal Misiurewicz parameters for unicritical correspondences | 20 |
| 02 | [`02_cusp_dimension/`](02_cusp_dimension/) | Cuspidal symmetry and Hausdorff dimension for the (3,2) correspondence | 37 |
| 03 | [`03_crescent_criterion/`](03_crescent_criterion/) | Reflection crescents and a rational spectral criterion for unicritical correspondences | 17 |
| 04 | [`04_phase_transitions/`](04_phase_transitions/) | Global phase architecture, horizon parity dichotomy, and super-unit Cantor Julia sets | 13 |
| 05 | [`05_antiholomorphic_exterior/`](05_antiholomorphic_exterior/) | Anti-holomorphic unicritical correspondences: Cantor sets and a Misiurewicz point | 12 |
| 06 | [`06_transversality/`](06_transversality/) | Transversality for unicritical correspondences at Misiurewicz points: a \(p\)-adic proof for coprime exponents | 11 |

All six papers use the AMS `amsart` class. Each is self-contained: no paper
in the series cites another, and the shared objects are redefined where
needed.

## Release set

1. **01** — closed-form minimal Misiurewicz parameters, the \((3,2)\) point
   and the irreducible \((q+1,q)\) family.
2. **02** — unconditional \((3,2)\) dimension interval
   \(1.22<\dim_H J_{c_M}=\dim_H K_{c_M}\le1.71<2\), area zero, parameter
   stability, and the collision/LEO structure.
3. **03** — universal reflection crescents, the two-bite reduction, the
   graph-directed spectral criterion, and the exact-rational \((4,3)\)
   resonance \(1.20\le\dim_H K_{-8}=\dim_H J_{-8}\le1.96<2\).
4. **04** — the four-zone global phase architecture, the horizon parity
   dichotomy, exact Bowen equality above \(C_{\mathrm{IFS}}\), and certified
   Cantor brackets.
5. **05** — the anti-holomorphic exterior Cantor theorem and the
   anti-Misiurewicz point \(c_\star=\overline{c_M}\), with anti-LEO reduced
   to an explicit accessibility lemma.
6. **06** — Siqueira's transversality condition at every Misiurewicz
   parameter of every coprime \((p,q)\), by a first-order \(p\)-adic
   valuation argument, with Arb-certified examples.

## Layout

Each directory contains `manuscript.pdf`, its LaTeX source, `README.md` with
the abstract and build command, `paper_configuration_record.md`, an
`evidence_map.md`, and `CITATION.bib`.

- Paper 01 uses `amsart` with `amsplain.bst` and `sn-bibliography.bib`; it carries `code/` with the \(p=11\) two-step certificate.
- Papers 02–06 use `amsart` with an embedded `thebibliography`.
- Paper 02 carries `figures/` and `code/`: the \(1.117\) family cover, the
  collision certificates, and the LEO note.
- Paper 03 carries `code/` with the exact-rational \((4,3)\) verifiers and
  the \((3,2)\) Moran families.
- Paper 04 carries `figures/` and `code/` with the Arb verifiers and the
  exact-rational \((4,3)\) verifiers.
- Paper 05 has no computational appendix.
- Paper 06 carries `code/verify_transversality.py`, the Arb/Acb certificate.

Build any paper with:

```sh
cd 01_misiurewicz_32 && latexmk -pdf manuscript.tex
cd 02_cusp_dimension && latexmk -pdf manuscript.tex
cd 03_crescent_criterion && latexmk -pdf manuscript.tex
cd 04_phase_transitions && latexmk -pdf manuscript.tex
cd 05_antiholomorphic_exterior && latexmk -pdf manuscript.tex
cd 06_transversality && latexmk -pdf manuscript.tex
```
