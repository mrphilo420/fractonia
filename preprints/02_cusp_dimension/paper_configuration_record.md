# Paper Configuration Record — Preprint 02

**Title:** Cuspidal Symmetry and Hausdorff Dimension for the \((3,2)\) Glynn
Correspondence at an Explicit Misiurewicz Parameter
**Author:** Marco C. Mandap
**Status:** Public preprint 02, revision 1.6 (9 December 2026).
**Operational mode:** preprint
**Template:** AMS `amsart`, 11pt A4

| Parameter | Value |
|---|---|
| **Topic** | Hausdorff dimension and measure of the \((3,2)\) unicritical Glynn correspondence at an explicit Misiurewicz parameter |
| **Research question / thesis** | At \(c_M = \tfrac32 - \tfrac{3\sqrt3}{2}i\), the correspondence \((w-c)^2 = z^3\) has \(1.22 < \dim_H J_{c_M} = \dim_H K_{c_M} \le 1.71 < 2\), zero area, and exponential area decay, although the \(\mu_2\)-involution forces global target-plane branch overlap and Siqueira's near-zero zero-area theorem does not apply (\(q^2 = 4 > 3 = p\)). |
| **Paper type** | Theoretical research article |
| **Discipline** | Complex dynamics; holomorphic correspondences; fractal geometry |
| **Target journal** | Preprint; journal TBD |
| **Reference style** | Inline `thebibliography` (9 references) |
| **MSC 2020** | Primary 37F35; Secondary 28A78, 28A80, 37F10, 37D35 |
| **Output format** | LaTeX, `amsart`; 37 pages |
| **Co-authors** | Single author |
| **Funding** | None. |
| **Body language** | EN |
| **Abstract** | Self-contained, 37-page manuscript |

## Contributions

- The unconditional two-sided interval
  \(1.22 < \dim_H J_{c_M} = \dim_H K_{c_M} \le 1.71 < 2\) at the explicit
  algebraic Misiurewicz parameter \(c_M = \tfrac32 - \tfrac{3\sqrt3}{2}i\),
  outside the \(q^2 < p\) range of Siqueira's zero-area theorem.
- Zero planar Lebesgue measure, empty interior, and exponential area decay
  \(\mathcal{L}^2(f_{c_M}^{-n}(D)) = O((0.8200)^n)\) on \(D = B(0,3.5)\), with
  no non-overlap hypothesis.
- The \(\mu_6 \cong \mu_3 \times \mu_2\) uniformization of the affine curve
  \((w-c)^2 = z^3\), including the global \(\mu_2\)-folding
  \(f_{c_M}(K_{c_M}) = 2c_M - f_{c_M}(K_{c_M})\).
- A reflection crescent in which the reflected sibling escapes, an
  edge-refined \(3\times 3\) conformal graph-directed system, the lower bound
  \(\dim_H K_{c_M} \ge 1.119\), uniform non-autonomous stability
  \(\dim_H K_{\mathbf{c}} \ge 1.118\) on
  \(\overline{B(c_M, 10^{-3})}^{\mathbb{N}}\), and the autonomous family
  \(\dim_H K_c \ge 1.117\) on
  \(\overline{B(c_M, 5\times10^{-3})}\).
- A 3566-word composition-IFS certificate, independent of the GDMS, giving
  \(\dim_H K_{c_M} > 1.22\) and, with \(J_{c_M}=K_{c_M}\), the unconditional
  fractal corollary \(\dim_T J_{c_M}=1<1.22<\dim_H J_{c_M}\).
- A singular cone-metric upper bound: matching the cusp exponent to the
  \((3,2)\) uniformizer exponent \(\tfrac23\) and balancing the residue at
  \(\bar c_M\) breaks the \(\alpha = 1\) postcritical barrier and gives
  \(\dim_H K_{c_M} \le 1.71\) and
  \(\mathcal{H}^{1.71}_{\mathrm{Euc}}(K_{c_M}) = 0\).
- The Arb-certified collision lemma
  \(K_{c_M}\cap(2c_M-K_{c_M})=\{c_M\}\), the three-petal partition
  \(P_k=\psi_k(K_{c_M})\) with \(P_k\cap P_l=\{0\}\) and
  \(f_{c_M,K}(P_k)=K_{c_M}\), the single-valued open \(3\)-to-\(1\) restriction
  \(f_{c_M,K}\), and local eventual onto-ness
  \(f_{c_M}^n(U)\cap K_{c_M}=K_{c_M}\) for every relatively open nonempty
  \(U\subseteq K_{c_M}\) and some \(n\ge1\), modulo Siqueira 2025b
  Theorem 7.1.
- Revision 1.2: an independent closed-form three-term weight gives
  \(\mathcal{L}_2 h_{11,10,1}/h_{11,10,1}\le0.93161\) and
  \(\mathcal{L}_{1.8}h_{15,10,4/5}/h_{15,10,4/5}\le0.97602\), hence a
  second proof of area zero and \(\dim_H K_{c_M}\le1.8<2\); the corrected
  Apollonius identity is recorded.
- The exact principal-root set
  \(K_{c_M}^{\mathrm{prin}} = \{0, c_M, \bar c_M, -3\}\), and the
  logarithmic-branch gap
  \(0.669 \le \dim_H K_{c_M}^{\mathrm{log}}
  \le \dim_P K_{c_M}^{\mathrm{log}}
  \le \overline{\dim}_B K_{c_M}^{\mathrm{log}} < 0.9116 < 1\).
- Six-set dimension equivalence for \(K_{c_M}\), \(J_{c_M}\), \(S\), \(W\),
  \(L\), and \(R_{\mathrm{prin}}\).
- Transversality at \(\cM\): the explicit derivative is \(w'(\cM)=-9/4\ne0\), so Siqueira's similarity theorem applies at \(\cM\).
- A \(50\)-digit Arb/Acb certificate suite covering the fixed point, crescent
  geometry, edge-refined GDMS, cone weights, logarithmic IFS, and four-step
  logarithmic escape, plus a \(128\)-bit Arb composition-IFS certificate in
  `code/glynn_certificate/`.

## Open items

- The exact value of \(\dim_H K_{c_M}\) is not determined; the proved interval
  is \([1.22, 1.71]\).
- The analogue of the \(1.22\) bound for other \((p,q)\) and the general
  transversality conjecture beyond the minimal two-step class remain open.
- The autonomous \(5\times10^{-3}\) family's \(W_2\) audit is numerical; the
  clean, trap, and edge-matrix inequalities are 50-digit Arb.
- The conditional Dinh–Sibony route (Proposition 8.5) is stated but not used
  in the main theorem; its collision hypothesis is now Theorem 7.1, while the
  support/invariance/entropy hypotheses on \(\mu_F\) remain open.
- The collision lemma is computer-assisted: its finite certificate is
  160-bit Arb (`code/collision/`), not a Lean proof. Local eventual onto-ness
  is proved modulo Siqueira 2025b Theorem 7.1; the dendrite property of
  \(K_{c_M}\) is not proved and is not used.
- The two-dimensional disk subdivisions are reproducible only with
  `python-flint`/Arb; `code/verify_independent.py` checks the finite
  inequalities and sector angles in `mpmath.iv`, but does not redo the
  subdivisions.
- Lemma 5.1(3) (sector separation) is now item 7 of the Arb transcript; the
  decimal angle margins have been replaced by outward-rounded enclosures.
- Journal selection, a priority search (Crossref, OpenAlex, arXiv), and a
  public DOI/URL for the preprints repository.
- Public sync: the sync layer maps `manuscript.tex`/`manuscript.pdf` to
  `manuscript.tex`/`manuscript.pdf` under `preprints/02_*`; the snapshot was
  synced on 7 December 2026.

## Build and audit

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex
```

Expected: 37 pages, no errors, no overfull boxes.

Certificate transcript:

```sh
cd code && python3 verify_v8_symmetry_certificates.py
```

Expected final line: `ALL V8 SYMMETRY-STRENGTHENED CERTIFICATES VERIFIED IN 50-DIGIT ARB: PASS`.

Composition-IFS certificate:

```sh
cd code/glynn_certificate && python3 certify.py certified_family.json 2000 700
```

Expected: 3566 certified, 0 failed, and a certified \(t=1.22\) sum at least
\(1.013>1\).

The claim-by-claim status is in `evidence_map.md`.
