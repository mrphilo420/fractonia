# Anti-holomorphic unicritical correspondences: Cantor sets and a Misiurewicz point

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 7 December 2026  
**Version:** 1.4 (7 December 2026)  
**Pages:** 12  
**Files:** `manuscript.pdf`, `manuscript.tex`

Revision 1.1 fixes the proof audit of 1 December 2026: the Fatou-core
closedness argument, the coding-map lemma, the Euclidean/hyperbolic
multiplier comparison, the open/closed disk precision, the conjugacy
remark, and the exterior-theorem citation.

Revision 1.2 adds Section 4: the anti-holomorphic Misiurewicz theorem
(\(J^{\rm anti}=K^{\rm anti}\) and
\(K^{\rm anti}=\bigcup (f^{\rm anti})^{-n}(0)\)) and its application at
\(c_\star=\overline{c_M}=3e^{i\pi/3}\).

Revision 1.3 (7 December 2026) adds Remark 5.2 on the non-transfer of the
holomorphic LEO structure at \(c_M\); records the Lean artifact count and
scope; and refreshes the bibliography and evidence map. It also makes the
expansion-factor convention in the repelling-cycle step explicit.

Revision 1.4 (7 December 2026) adds Remark 4.6, which reduces local eventual
ontoness of \(f_{c_\star}^{\mathrm{anti}}\) on
\(K_{c_\star}^{\mathrm{anti}}\) to the accessibility lemma (A) for the
critical value \(c_\star\), and updates the abstract, the introduction,
the canonical-orbifold remark, Remark 5.2, the evidence map, and the
configuration record. The reduction uses the uniform orbifold contraction
(Lemma 4.3 plus a local Schwarz–Pick extension at the three cone points) and
the coding map from the full shift; it does not use the collision lemma, an
Arb certificate, or a global branch theorem. The lemma (A) is numerically
supported but not proved.

## Abstract

For coprime integers \(p>q\ge2\) and \(c\in\mathbb C\), consider the
anti-holomorphic unicritical correspondence
\[
  f_c^{\mathrm{anti}}(z)
  =\{w\in\mathbb C:(w-c)^q=\bar z^p\}.
\]
We prove that for
\[
  |c|>C_{\mathrm{IFS}}(p,q)
  :=\frac{(1+\sin(\pi/q))^{q/(p-q)}}{(\sin(\pi/q))^{p/(p-q)}},
\]
the filled set \(K_c^{\mathrm{anti}}\) is a nonempty totally disconnected
compact Cantor set and
\[
  J_c^{\mathrm{anti}}=K_c^{\mathrm{anti}},
\]
for both the boundary definition and the closure-of-repelling-cycles
definition. The proof uses the anti-conformal inverse IFS and a Schwarz--Pick
contraction in the Poincar\'e metric. In the complementary regime
\(|c|\le c_{\mathrm{sn}}(p,q)\), a disk is forward invariant under every
branch, so \(K_c^{\mathrm{anti}}\) has interior and
\(J_c^{\mathrm{anti}}\) is a proper subset of \(K_c^{\mathrm{anti}}\).
At \(c_\star=\overline{c_M}=3e^{i\pi/3}\), we prove
\(J_{c_\star}^{\mathrm{anti}}=K_{c_\star}^{\mathrm{anti}}\), identify
the filled set as the union of the preimages of \(0\), and reduce local
eventual ontoness on \(K_{c_\star}^{\mathrm{anti}}\) to an explicit
accessibility lemma for the critical value.

## Status

Preprint. The exterior theorem is self-contained; it depends only on the
standard Schwarz--Pick lemma and the definition of
\(C_{\mathrm{IFS}}\). Section 4 is the anti-holomorphic transcription of
Siqueira's Misiurewicz orbifold/subhyperbolicity theorem; the only cited
technical input is the orbifold contraction theorem. Remark 4.6 reduces
anti-LEO to the accessibility lemma (A) by a local Schwarz–Pick extension at
the cone points and the coding map; it does not use a global branch theorem.

The \(c_\star\) conclusions are the set-theoretic identity
\(J_{c_\star}^{\mathrm{anti}}=K_{c_\star}^{\mathrm{anti}}\), the preimage
description
\(K_{c_\star}^{\mathrm{anti}}=\bigcup (f_{c_\star}^{\mathrm{anti}})^{-n}(0)\),
and the reduction of anti-LEO to (A) (Remark 4.6); no dimension or area
statement is made. Local eventual ontoness for the holomorphic
correspondence at \(c_M\) does not transfer directly: \(\iota\) conjugates
\(f_{c_\star}^{\mathrm{anti}}\) to the anti-holomorphic correspondence at
\(c_M\), not to the holomorphic one. Anti-LEO at \(c_\star\) is reduced
directly to (A), which is numerically supported but open.

## Relation to the holomorphic case

The holomorphic and anti-holomorphic correspondences are related by target
conjugation, not by a conjugacy of the forward dynamics. This note proves
\(J=K\) and the preimage description at \(c_\star\), and reduces anti-LEO to
the accessibility lemma (A); it makes no dimension or area claim there and
does not transfer any holomorphic dimension bound.

## Formalization

The Lean 4 artifact contains 55 source files: the root
`Fractonia.lean`, 42 content modules in its import closure, four standalone
modules, and eight `Transversality/` modules. Its audited declarations use only
`[propext, Classical.choice, Quot.sound]`. The artifact formalizes
holomorphic correspondence controls; none of the anti-holomorphic results in
this note is formalized.

## Build

```sh
latexmk -pdf manuscript.tex
```

## Citation

See `CITATION.bib`.
