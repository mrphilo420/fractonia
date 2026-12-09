# Paper Configuration Record — Paper 06

**Title:** Transversality for unicritical correspondences at Misiurewicz points: a \(p\)-adic proof for coprime exponents  
**Status:** PREPRINT (9 December 2026, revision 2)  
**Operational mode:** preprint  
**Template:** AMS `amsart`, embedded `thebibliography`

| Parameter | Value |
|---|---|
| **Topic** | Siqueira's transversality condition for unicritical correspondences \((w-c)^q=z^p\) |
| **Research question / thesis** | Siqueira proved \(w'(a)\ne0\) at every Misiurewicz point only for the reducible \((4,2)\) correspondence. The conjecture is open for general \((p,q)\). This paper proves it for every coprime \(p>q\ge2\), every minimal preperiod, and every exact cycle length, by a first-order \(p\)-adic valuation argument on the critical orbit. |
| **Paper type** | Theoretical research article |
| **Discipline** | Complex dynamics; holomorphic correspondences; \(p\)-adic valuations |
| **Target journal** | Preprint; journal TBD |
| **Reference style** | `amsplain` (embedded) |
| **MSC 2020** | Primary 37F10; Secondary 37F05, 11S15 |
| **Output format** | LaTeX, `amsart`; 11 pages |
| **Existing materials** | Private proof notes `TRANSVERSALITY-PROOF-2026-12-09.md`, `TRANSVERSALITY-CYCLE-INDUCTION-2026-12-09.md`; hostile audits `TRANSVERSALITY-AUDIT-2026-12-09.md`, `TRANSVERSALITY-AUDIT-QUICK-2026-12-09.md` |
| **Co-authors** | Single author — Marco C. Mandap |
| **Funding** | No specific funding was received for this work. |
| **Body language** | EN |
| **Abstract** | Self-contained, no citations |

## Contributions

- The general coprime theorem: \(w'(a)\ne0\) at every Misiurewicz parameter of every coprime \((p,q)\), every minimal preperiod, every exact cycle length.
- The orbit-difference identity \(w(c)=u_{\ell+n}(c)-u_\ell(c)\) and the seam factorization \(w'=(D_\ell/\eta)(V_{\ell+n-1}-\eta V_{\ell-1})\).
- The integrality lemma \(v(a)\ge0\), \(v(z_j)\ge0\), forced by the valuation recursion and the closure.
- The cyclotomic prime lemma: a prime \(\mathfrak p\mid p\) with \(v(\eta-1)<v(p)\), including the exceptional \(d=2\), \(p\equiv2\pmod4\) case.
- The refutation of the naive \((\eta-1)^2\) unit factorization, with an exact degenerate \((3,2)\) counterexample.
- The scope statement: the method covers all non-coprime pairs except \(p=2q\), \(\eta=-1\); \((4,2)\) is Siqueira's.
- The first non-coprime family: \((2q,q)\), \((\ell,n)=(2,1)\), \(\eta=-1\), proved for every \(q\ge2\) by the exact resultant; Lean-checked in `Transversality/P2QEtaMinusOne.lean`.
- Arb/Acb certified examples and exact elimination data.

## Open items

- The general non-coprime \(p=2q\), \(\eta=-1\) cases remain open beyond the \((2,1)\) family; for \((6,3)\), the cases with \(\ell\ge3\) or \(n\ge2\) remain open.
- The valuation core and the cyclotomic-prime lemma, including its passage to a general number field (`Transversality/CyclotomicPrimeTransfer.lean`), are Lean-formalized.
- Journal submission and a final priority search (Crossref, OpenAlex, arXiv, MathSciNet, zbMATH).
- The paper does not claim the full literal conjecture for all integer pairs.

## Build and audit

```sh
latexmk -pdf manuscript.tex
python3 code/verify_transversality.py
```

The proof has passed two independent hostile audits: a full line-by-line audit
(main theorem correct; one auxiliary TUL gap plus justification fixes, all
fixed) and a quick second audit of the revised text (ACCEPT 9/9). The
certificate script passes all targets.
