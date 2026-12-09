# Paper Configuration Record — Paper 01

**Title:** Explicit minimal Misiurewicz parameters for unicritical correspondences: the (3,2) point and an infinite irreducible family  
**Status:** PUBLIC SNAPSHOT (9 December 2026, revision 7)  
**Operational mode:** preprint  
**Template:** AMS `amsart`, `amsplain`

| Parameter | Value |
|---|---|
| **Topic** | Closed-form Misiurewicz parameters for the unicritical correspondence \((w-c)^q=z^p\) |
| **Research question / thesis** | The cited literature records no \((3,2)\) Misiurewicz value. The two-step orbit \(0\to c\to a\to a\) forces \(a=\omega c\) and \(c=(\omega-1)^2\); at \(\omega=e^{2\pi i/3}\) this gives \(c_M=\tfrac32-\tfrac{3\sqrt3}{2}i\). The critical orbit is strictly preperiodic to a repelling fixed point, the escaping sibling leaves the bounded set, and the reduced orbifold is \((2,3,3,\infty)\) with \(\chi_{\mathrm{red}}=-5/6\). Siqueira's full canonical orbifold is infinitely ramified at \(c_M\), with divergent characteristic. |
| **Paper type** | Theoretical research article |
| **Discipline** | Complex dynamics; holomorphic correspondences; formalized mathematics |
| **Target journal** | Preprint; journal TBD |
| **Reference style** | `amsplain` |
| **MSC 2020** | Primary 37F10; Secondary 37F05, 30F10, 37F35 |
| **Output format** | LaTeX, `amsart`; 20 pages |
| **Existing materials** | Lean artifact with 42 content modules, four standalone modules, and eight `Transversality/` modules (55 source files); paper-specific modules `Cusp/GlynnCusp`, `Cusp/GlynnPostcritical`, `Cusp/GlynnPostcriticalSet`, `Cusp/GlynnMisiurewicz`, `Dimension/GlynnDimension` |
| **Co-authors** | Single author — Marco C. Mandap |
| **Funding** | No specific funding was received for this work. |
| **Body language** | EN |
| **Abstract** | Self-contained, no citations |

## Contributions

- The closed form \(c_M=\tfrac32-\tfrac{3\sqrt3}{2}i\).
- The critical orbit \(0\to c_M\to\bar c_M\to\bar c_M\), with \(\bar c_M\) repelling.
- The escaping sibling \(w=\tfrac32-\tfrac{9\sqrt3}{2}i\) and its forward-invariant escape region.
- The exact complex multiplier \((3\sqrt3/2)e^{i\pi/6}=9/4+i\,3\sqrt3/4\), of modulus \(3\sqrt3/2>1\).
- The reduced orbifold \((2,3,3,\infty)\), \(\chi_{\mathrm{red}}=-5/6\), and the bounded-postcritical minimality.
- The distinction between the reduced orbifold and Siqueira's full canonical orbifold, whose characteristic diverges at \(c_M\).
- The \((4,2)\) comparison \(c=-2\), the numerical status of the \((5,2)\) value, and the no-real-parameter statement for \((3,2)\).
- The kernel/hand/cited audit of the Lean appendix.
- The \(p=11\) two-step Arb certificate: every \(c\in\mathcal T_{11,2}\) is a minimal Misiurewicz parameter, extending the certified range from \(p\le10\) to \(p\le11\).
- Transversality for every minimal two-step Misiurewicz parameter of every coprime \((p,q)\), with explicit derivative \(r(r-1)(\omega-1)^{2}/\omega\ne0\); consequently Siqueira's Multibrot-set similarity theorem applies at these parameters.
- Transversality at every Misiurewicz parameter of every coprime \((p,q)\), for every preperiod and cycle length (Theorem 6.1), by a first-order \(p\)-adic valuation argument; the naive \((\eta-1)^{2}\) unit factorization is false (Remark 6.3).

## Open items

- Journal submission and a final priority search (Crossref, OpenAlex, arXiv).
- A public URL or DOI for the `lean/` artifact at submission.
- The paper does not claim that \(c_M\) is a distinguished tip of the Multibrot set \(M_{3,2}\).
- The \((5,2)\) two-step value is compared numerically with the recorded value; the paper does not claim they coincide.
- Whether \(\mathcal M_{p,2}^{\min}=\mathcal T_{p,2}\) for \(p\ge13\) remains open; the one-step criterion fails from \(p=11\) and the two-step certificate is currently checked at \(p=11\).
- The non-coprime Siqueira transversality cases outside \((4,2)\) remain open; the valuation argument covers every coprime pair and fails at \(p=2q\), \(\eta=-1\).

## Build and audit

```sh
latexmk -pdf manuscript.tex
```

The Lean evidence is mapped in `evidence_map.md`; the live audit is the
`#print axioms` block in the audited modules and `lean/axiom-audit-*.txt`.
