# Paper Configuration Record — Anti-holomorphic correspondence note

**Title:** Anti-holomorphic unicritical correspondences: Cantor sets and a Misiurewicz point  
**Status:** PREPRINT (30 November 2026; revision 1.4, 7 December 2026)  
**Operational mode:** preprint  
**Template:** LaTeX `amsart`, 11pt

| Parameter | Value |
|---|---|
| **Topic** | Anti-holomorphic unicritical correspondence, exterior strong separation, Cantor Julia set |
| **Research question / thesis** | For coprime \(p>q\ge2\) and \(|c|>C_{\mathrm{IFS}}(p,q)\), the anti-holomorphic correspondence \((w-c)^q=\bar z^p\) has \(J_c^{\mathrm{anti}}=K_c^{\mathrm{anti}}\), a Cantor set. For \(|c|\le c_{\mathrm{sn}}\), a disk is forward invariant, so the Fatou core is nonempty. At the anti-Misiurewicz point \(c_\star=\overline{c_M}=3e^{i\pi/3}\), \(J^{\mathrm{anti}}=K^{\mathrm{anti}}\), and anti-LEO is reduced to the accessibility lemma (A) for the critical value. |
| **Paper type** | Short theoretical note |
| **Discipline** | Complex dynamics; anti-holomorphic correspondences |
| **Target journal** | *Proceedings of the American Mathematical Society* / *ETDS* (short note) |
| **Reference style** | `amsart`; manual bibliography |
| **MSC 2020** | 37F10 (primary); 37F35, 28A80 |
| **Output format** | LaTeX `amsart`; 12 pages |
| **Co-authors** | Single author — Marco C. Mandap |
| **Funding** | No specific funding was received for this work. |
| **Body language** | EN |
| **Formalization** | Lean 4 artifact: 55 source files (root, 42 content modules, four standalone modules, eight `Transversality/` modules); holomorphic correspondence controls only, no anti-holomorphic results |

## Contributions

- Definition of the anti-holomorphic unicritical correspondence and its
  existential filled set.
- Exterior theorem: for \(|c|>C_{\mathrm{IFS}}(p,q)\),
  \(K_c^{\mathrm{anti}}\) is a Cantor set and
  \(J_c^{\mathrm{anti}}=K_c^{\mathrm{anti}}\) under both the boundary and
  dynamical definitions.
- Fatou-core counterpart: for \(|c|\le c_{\mathrm{sn}}\),
  \(\operatorname{int}K_c^{\mathrm{anti}}\neq\emptyset\) and
  \(J_c^{\mathrm{anti}}\subsetneq K_c^{\mathrm{anti}}\).
- Proof via anti-conformal inverse IFS, strong separation, and Schwarz--Pick
  contraction in the Poincar\'e metric.
- Anti-holomorphic Misiurewicz theorem: if the critical point has a unique
  bounded strictly preperiodic orbit, then \(J^{\mathrm{anti}}=K^{\mathrm{anti}}\)
  and \(K^{\mathrm{anti}}=\bigcup (f^{\mathrm{anti}})^{-n}(0)\).
- Application at \(c_\star=\overline{c_M}\): the critical orbit is
  \(0\mapsto c_\star\mapsto c_M\mapsto c_M\), the fixed multiplier is
  \(-9/4-3\sqrt3 i/4\) with modulus \(3\sqrt3/2>1\), and the canonical
  orbifold is hyperbolic.
- Reduction of anti-LEO at \(c_\star\) (Remark 4.6): the uniform orbifold
  contraction (Lemma 4.3 plus a local Schwarz–Pick extension at the three
  cone points) and the coding map from the full shift reduce local eventual
  ontoness on \(K_{c_\star}^{\mathrm{anti}}\) to the accessibility lemma (A)
  for the critical value \(c_\star\). The reduction does not use the collision
  lemma, an Arb certificate, or a global branch theorem. Lemma (A) is
  numerically supported (\(190^\circ\) gap) but open.
- Non-transfer remark: holomorphic local eventual ontoness at \(c_M\) does
  not transfer to \(c_\star\), because \(\iota\) conjugates
  \(f_{c_\star}^{\mathrm{anti}}\) to the anti-holomorphic correspondence at
  \(c_M\), not to the holomorphic one. Anti-LEO at \(c_\star\) is nevertheless
  reduced directly to the accessibility lemma (A) (Remark 4.6); no dimension
  or area statement is made.

## Open items

- Sharpness of \(C_{\mathrm{IFS}}\) for the actual attractor is not claimed;
  the threshold is exact for the centered-disk criterion.
- The paper is topological. No dimension or area statement is made for
  \(K_{c_\star}^{\mathrm{anti}}\). Anti-LEO is reduced directly to the
  accessibility lemma (A) (Remark 4.6), not transferred from \(c_M\); the
  holomorphic LEO structure does not transfer. The lemma (A) is open.
- The anti-holomorphic results are not formalized in Lean. The artifact's 55 source files (root, 42 content modules, four standalone, eight `Transversality/`
  modules) cover holomorphic correspondence controls only.
- The Misiurewicz proof cites Siqueira's orbifold contraction theorem; the
  anti-holomorphic transcription is the new part.

## Build

```sh
latexmk -pdf manuscript.tex
```
