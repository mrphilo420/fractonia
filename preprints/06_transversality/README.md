# Transversality for unicritical correspondences at Misiurewicz points: a \(p\)-adic proof for coprime exponents

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 9 December 2026  
**Version:** 1 (9 December 2026)  
**Pages:** 11  
**Files:** `manuscript.pdf`, `manuscript.tex`, `code/verify_transversality.py`, `code/verify_transversality.out`

## Abstract

For coprime integers \(p>q\ge2\), the correspondence
\(f_c(z)=\{w\in\mathbb C:(w-c)^q=z^p\}\) is the multivalued form of
\(z^{p/q}+c\). Siqueira introduced a transversality condition \(w'(a)\ne0\) at
a Misiurewicz parameter \(a\), proved it for the reducible \((4,2)\)
correspondence, and left the general \((p,q)\) case open. We prove it for
every coprime \(p>q\ge2\), every minimal preperiod, and every exact cycle
length. The proof is elementary: the critical orbit is integral at every
prime over \(p\); the branch derivatives are divisible by \(p\); the cycle
seam contributes a nontrivial \(p\)-th root of unity \(\eta\); and a
cyclotomic prime makes \(v(\eta-1)<v(p)\). The transversality derivative is
then first order in \(\eta-1\),
\[
  v(w'(a))=v(D_\ell)+v(\eta-1)>0.
\]
The natural \((\eta-1)^2\) unit factorization is false; we give an exact
degenerate counterexample and identify the correct first-order mechanism. The
general non-coprime cases remain open; the first \((2q,q)\) family, preperiod
two and cycle length one, is proved. Arb-certified examples and
exact elimination data are included.

## Status labels

- Main theorem: **PROVED-BY-HAND**; the algebraic valuation core and the
  cyclotomic-prime lemma, including the passage to the dynamical field, are
  **LEAN**-formalized (`Transversality/` modules). Not peer-reviewed.
- Explicit examples: **CERTIFIED** with Arb/Acb ball arithmetic
  (`code/verify_transversality.py`).
- The \((2q,q)\), \((\ell,n)=(2,1)\), \(\eta=-1\) family (Proposition 6.3):
  **PROVED-BY-HAND**; Lean-checked in
  `Transversality/P2QEtaMinusOne.lean`.
- General non-coprime \(p=2q\), \(\eta=-1\) beyond the \((2,1)\) family:
  **OPEN**.
- The \((6,3)\), \((2,1)\) numerical check in Remark 6.2 is **superseded** by
  Proposition 6.3 and retained as a cross-check.

## Build

```sh
latexmk -pdf manuscript.tex
python3 code/verify_transversality.py
```

The manuscript uses the AMS `amsart` class with an embedded
`thebibliography`; the certificate uses `python-flint` (`ctx.dps = 80`).
