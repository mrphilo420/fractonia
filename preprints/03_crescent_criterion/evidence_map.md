# Evidence Map — Crescent criterion

Status labels: **PROVED** (analytic proof in the manuscript), **CERTIFIED**
(finite certificate, code included), **LEAN** (kernel-checked in the Lean 4
artifact), **STANDARD** (standard theorem cited), **EXTERNAL** (cited input),
**CITED (background)** (context only, not a load-bearing input). A combined
label such as **PROVED + EXTERNAL** means the proof is in the manuscript
modulo the cited input.

| Item | Statement | Status | Evidence |
|---|---|---|---|
| Lemma 2.1 | The \((q-1)\)-bite sector equals \(\mathbb H_{c,q}\), an open sector of opening \(2\pi/q\) | PROVED | Exact trigonometric identity in the proof |
| Lemma 2.2 | The \(p\) inverse branches are univalent on \(\mathbb H_{c,q}\) and have disjoint images of width \(2\pi/p\) | PROVED | Argument injection; no computation |
| Theorem 2.3 | Universal reflection crescent: univalent branches and disjoint images for every coprime \(p>q\ge2\) | PROVED | Follows from Lemmas 1.1–1.2 |
| Theorem 2.4 | Two-bite reduction: the \((q-1)\)-bite crescent equals the two-bite crescent cut by \(b_1,b_{q-1}\), so the component containing \(0\) is unchanged | PROVED | Sine identities and nearest-root argument |
| Lemma 2.5 | Koebe diameter lower bound | STANDARD | Koebe \(1/4\)-theorem |
| Lemma 2.6 | Cylinder-to-ball / Frostman criterion | STANDARD | Falconer, Prop. 4.2; stopping-time argument |
| Theorem 2.7 | Single-state spectral lower bound \(\sum c_i^s>1\Rightarrow\dim_H\Lambda\ge s\) | PROVED | Bernoulli measure plus Lemma 2.6 |
| Theorem 2.9 | Two-cylinder spectral bound \(\rho(B(s))>1\Rightarrow\dim_H K_c\ge s\) | PROVED | Full edge-shift proof: chain rule, Koebe diameter, edge/vertex spectrum, Markov measure, mass distribution |
| Corollary 2.10 | Crescent criterion: \(B(s)v>v\Rightarrow\dim_H K_c\ge s\) | PROVED | Theorem 2.9 applied to the clean-branch cylinders |
| Theorem 2.12 | Zero area from \(\mathcal L_2 h\le\gamma h\) | PROVED | Change of variables on the slit disk; branch cut has zero area |
| Theorem 2.13 | Cone-metric upper bound: \(\mathcal L_t h\le\gamma h\Rightarrow\dim_H K_c\le t\) | PROVED | \(d_h\)-metric proof; the path-lifting/detour step is included |
| Section 2.5, lower bound | \(1.20\le\dim_H K_{-8}\) | CERTIFIED | `code/certify_43_rational.py` and `code/certify_43_rational_geometry.py`; exact Fractions |
| Section 2.5, upper bound | \(\dim_H K_{-8}\le1.96\) | CERTIFIED + Theorem 2.13 | `code/certify_43_cone_rational.py`, pair \((49/25,499/500)\); exact Fractions |
| Section 2.5, area zero | \(\mathcal L^2(K_{-8})=0\) | CERTIFIED + Theorem 2.12 | `code/certify_43_cone_rational.py`, pair \((2,39/40)\); exact Fractions |
| Appendix A | AXY identity, near-singular bounds, quadtree audit | PROVED + CERTIFIED | Analytic identities plus exact-rational box audit |
| Section 2.6, criterion | \(a_w<1\) and \(\sum b_w^t>1\) for a finite outer-prefix-free family on the \((3,2)\) lune imply \(\dim_H K_{c_M}>t\) | STANDARD + CERTIFIED | Mauldin--Urbański formula for a finite conformal IFS with OSC; Arb certification |
| Section 2.6, 8-word family | \(\dim_H K_{c_M}>1.01\) with 8 words | CERTIFIED | `code/route2/small_family_8w_t101.json`; 128-bit Arb; sum \(1.002425343\ldots\), max \(a_w\le0.842001011\ldots\) |
| Section 2.6, 39-word family | \(\dim_H K_{c_M}>1.1\) with 39 words | CERTIFIED | `code/route2/small_family_39w_t110.json`; 128-bit Arb; sum \(1.025396412\ldots\), max \(a_w\le0.383541703\ldots\) |
| Section 2.6, comparison | The direct Moran test is a distinct scalar test, not the two-cylinder criterion | PROVED (method) | Comparison of eq. (5) with Theorem 2.9: no edge matrix \(B(s)\); the report is included in `code/route2/` |
| Lean artifact | Two-bite set identity, sibling escape, branch injectivity/disjointness for \(q\ge3\) | LEAN | `lean/Dimension/VoronoiCrescentPQ.lean`; 42 content modules, four standalone modules, and eight `Transversality/` modules (55 source files); audited declarations use `[propext, Classical.choice, Quot.sound]` |
| External input | Misiurewicz theorem \(J=K\) | EXTERNAL | Siqueira 2025b, Theorem 7.3 |
| Background | Hyperbolic/thermodynamic theory of unicritical correspondences | CITED (background) | Siqueira (2022, 2023); cited for context, not used as a load-bearing input |

## Trust boundary

The main verification path in `certify_43_cone_rational.py` uses only
`Fraction` and integer arithmetic. The `flint`/Arb import is confined to an
optional cross-check section. The lower-bound geometry and matrix checks are
likewise exact-rational. The \((3,2)\) families of Section 2.6 are a separate
trust base: 128-bit Arb ball arithmetic, not exact rationals, and they are
not used in the \((4,3)\) conclusions. The Lean artifact is kernel-checked
with standard axioms only; it covers the two-bite set identity and the
branch-image disjointness, not the numerical dimension bounds. The other
external mathematical inputs are the cited standard mass-distribution theorem,
the Mauldin--Urbański formula, and Siqueira's Misiurewicz theorem for \(J=K\).
The cone-metric theorems and their path-lifting/detour step are proved in the
manuscript.
