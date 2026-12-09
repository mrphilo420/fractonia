# Contents

## Preprints

| folder | title | pages | formats |
|---|---|---:|---|
| `preprints/01_misiurewicz_32/` | Explicit minimal Misiurewicz parameters for unicritical correspondences | 20 | PDF, TeX |
| `preprints/02_cusp_dimension/` | Cuspidal symmetry and Hausdorff dimension for the (3,2) correspondence | 37 | PDF, TeX, figures, code |
| `preprints/03_crescent_criterion/` | Reflection crescents and a rational spectral criterion for unicritical correspondences | 17 | PDF, TeX, code |
| `preprints/04_phase_transitions/` | Global phase architecture, horizon parity dichotomy, and super-unit Cantor Julia sets | 13 | PDF, TeX, figures, code |
| `preprints/05_antiholomorphic_exterior/` | Anti-holomorphic unicritical correspondences: Cantor sets and a Misiurewicz point | 12 | PDF, TeX |
| `preprints/06_transversality/` | Transversality for unicritical correspondences at Misiurewicz points: a \(p\)-adic proof for coprime exponents | 11 | PDF, TeX, code |

Each folder contains `manuscript.pdf`, its LaTeX sources, `README.md` with
the abstract and build command, `paper_configuration_record.md`, an
`evidence_map.md`, and `CITATION.bib`. Paper 02 carries `figures/` and
`code/` (the `family-1.117/` cover, the `collision/` certificates, and the
`leo/` note); paper 03 carries the exact-rational `code/`; paper 04 carries
`figures/` and the Arb and exact-rational `code/`; paper 06 carries the
Arb/Acb transversality certificate `code/verify_transversality.py`. All six
papers use the AMS `amsart` class.

## Lean artifact

`lean/` contains 42 content modules in the `Fractonia` closure, eight
`Transversality/` modules, 55 source files, and the axiom
audits. The audited focus:

| module | result |
|---|---|
| `GlynnZeroFilled.lean` | \(K_0=\overline{\mathbb D}\), \(J_0=S^1\), \(\operatorname{int}K_0=\mathbb D\) |
| `GlynnCusp.lean` | \(0,c_M,\bar c_M\in K_{c_M}\); escape bound; escaping sibling excluded |
| `GlynnPostcritical.lean` | every bounded forward orbit of \(0\) stays in \(\{0,c_M,\bar c_M\}\) |
| `GlynnPostcriticalSet.lean` | bounded postcritical set is \(\{0,c_M,\bar c_M\}\); strict preperiodicity; multiplier \(>1\) |
| `GlynnDimension.lean` | tangent obstruction; non-real multiplier; reduction of the no-single-arc theorem to geometric inputs |
| `Ratio.lean` | real ratio-limit core |

The full module list and counts are in `lean/README.md`; the module-by-module
map is `lean/MODULE_MAP.md`, and the exact statements are `lean/THEOREMS.md`.
Axiom audits (21): `lean/axiom-audit-abstract-bounds.txt`,
`lean/axiom-audit-cusp.txt`, `lean/axiom-audit-cylinder-counting.txt`,
`lean/axiom-audit-dendrite.txt`, `lean/axiom-audit-dimension.txt`,
`lean/axiom-audit-disks.txt`, `lean/axiom-audit-external-deps.txt`, `lean/axiom-audit-freeness.txt`,
`lean/axiom-audit-green.txt`, `lean/axiom-audit-misiurewicz.txt`,
`lean/axiom-audit-p2q-eta-minus-one.txt`,
`lean/axiom-audit-postcritical-set.txt`, `lean/axiom-audit-uniformizer.txt`,
`lean/axiom-audit-uniformizer-pq.txt`, `lean/axiom-audit-transversality.txt`,
`lean/axiom-audit-unit-circle.txt`,
`lean/axiom-audit-voronoi-pq.txt`, `lean/axiom-audit-wave.txt`,
`lean/axiom-audit-writeup.txt`, `lean/axiom-audit-zero-area.txt`,
`lean/axiom-audit-zone-one-pq.txt`.
