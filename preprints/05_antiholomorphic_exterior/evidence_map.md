# Evidence Map — Anti-holomorphic exterior note

**Status key.** `PROVED` = complete proof in the manuscript. `PROVED / CITED`
= proof given here with cited external inputs. `DEFINITION` = definition.
`CITED` = external statement used only for context. `ANALOGUE` = parallel
holomorphic statement, not used in any proof. `NOT FORMALIZED` = no Lean
module covers the item.

| Item | Statement | Status | Evidence |
|---|---|---|---|
| Definition 1.1 | Existential filled set and boundary Julia set | DEFINITION | — |
| Theorem 1.2(1) | For \(|c|>C_{\mathrm{IFS}}\), \(K_c^{\mathrm{anti}}\) is a Cantor set and \(J=K\) | PROVED | Sections 2.1–2.4 |
| Theorem 1.2(2) | For \(|c|\le c_{\mathrm{sn}}\), \(\operatorname{int}K\neq\emptyset\) and \(J\subsetneq K\) | PROVED | Section 3 |
| Section 2.1 | Trapping disk and anti-conformal inverse IFS | PROVED | Modulus estimate |
| Section 2.3 | Strong separation of the \(p\) inverse branches | PROVED | Angular separation \(2\arcsin(R/|c|)<2\pi/q\) |
| Section 2.4 | Poincaré contraction of the anti-holomorphic branches | PROVED | Schwarz–Pick plus conjugation isometry |
| Section 2.4 | Coding map \(\pi:\Sigma_p\to K\) is a homeomorphism | PROVED | Branch injectivity, strong separation, comparable metrics, König |
| Section 2.4 | Periodic points are repelling | PROVED | Hyperbolic contraction at a fixed point gives Euclidean derivative \(>1\) |
| Theorem 1.2(1), dynamical \(J\) | Repelling periodic points are dense | PROVED | Periodic words dense; inverse branches strict contractions |
| Theorem 1.2(2), closedness | \(K\) is compact in the Fatou-core regime | PROVED | Escape radius \(R_0\) plus König; \(\partial K\subseteq K\) |
| Remark 5.1 | Conjugacy correction | PROVED | Target-only relation; true \(\iota\)-conjugacy \(f_c^{\mathrm{anti}}\leftrightarrow f_{\bar c}^{\mathrm{anti}}\) |
| Theorem 4.2 | Anti-holomorphic Misiurewicz theorem: \(J^{\mathrm{anti}}=K^{\mathrm{anti}}\) and \(K^{\mathrm{anti}}=\bigcup (f^{\mathrm{anti}})^{-n}(0)\) | PROVED / CITED | Anti-holomorphic transcription of Siqueira, Theorem 7.3; Lemmas 4.3–4.4 |
| Lemma 4.3 | Orbifold contraction for anti-holomorphic inverse branches | PROVED / CITED | Siqueira, Theorem 6.1 and Lemma 6.2; only \(|g'|\) enters |
| Lemma 4.4 | Analytic continuation to the critical point | PROVED | Anti-holomorphic monodromy/Montel; Siqueira, Lemma 7.2 |
| Corollary 4.5 | At \(c_\star=\overline{c_M}\), \(J=K\) | PROVED | Exact postcritical orbit and multiplier, recomputed from \(w=c_\star-\bar z^{3/2}\); Theorem 4.2 |
| Lemma 4.6 | Accessibility of \(c_\star\) along the straight ray \(\gamma(t)=c_\star+te^{i\pi/4}\) | PROVED | Elementary \(R=7/2\) escape, Taylor bound, and self-expanding escaping wedge \(W\) at \(c_M\) |
| Theorem 4.7 | Anti-LEO at \(c_\star\) on \(K_{c_\star}^{\mathrm{anti}}\) | PROVED / CITED | Lemma 4.6, uniform orbifold contraction (Lemma 4.3 / Siqueira 2025b Thm 6.1 + local Schwarz--Pick at cone points), and full-shift coding map |
| Remark 5.2 | Non-transfer of holomorphic local eventual ontoness; direct anti-LEO proof | PROVED | \(\iota\)-conjugacy \(f_{c_\star}^{\mathrm{anti}}\leftrightarrow f_{c_M}^{\mathrm{anti}}\); Theorem 4.7 |
| External input | Siqueira's Misiurewicz orbifold theorem | CITED | arXiv:2509.05682v2, Theorems 6.1, 7.1–7.3; Indiana Univ. Math. J. (accepted) |
| Holomorphic analogue | Holomorphic \(C_{\mathrm{IFS}}\) Cantor theorem | ANALOGUE | Same centered-disk argument; not used in the proof |
| Formalization status | Lean 4 artifact: 55 source files (root, 42 content modules, four standalone modules, eight `Transversality/` modules) | NOT FORMALIZED | Holomorphic correspondence controls only; no anti-holomorphic module |

## Trust boundary

The note is a classical proof; it uses no interval arithmetic and no computer
certificate. It uses standard one-variable tools (Schwarz–Pick, Montel,
monodromy, König's lemma) together with Siqueira's Misiurewicz orbifold
theorem, which is cited, not reproved. Lemma 4.6 proves accessibility of
\(c_\star\) by an elementary ray-and-wedge argument, and Theorem 4.7 proves
anti-LEO using the orbifold contraction lemma and a local Schwarz–Pick
extension at the three cone points, not a global branch theorem. The
holomorphic \(C_{\mathrm{IFS}}\) theorem is
an analogue, not an input. No holomorphic dimension bound is used in any
proof. None of the anti-holomorphic
results in this note is formalized in Lean.
