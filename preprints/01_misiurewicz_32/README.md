# Explicit minimal Misiurewicz parameters for unicritical correspondences: the (3,2) point and an infinite irreducible family

**Author:** Marco C. Mandap, Bulacan State University  
**Date:** 9 December 2026  
**Version:** 7 (9 December 2026)  
**Pages:** 20  
**Files:** `manuscript.pdf`, `manuscript.tex`, `sn-bibliography.bib`, `code/`

## Abstract

For integers \(p>q\ge2\), the correspondence
\(f_c(z)=\{w\in\mathbb C:(w-c)^q=z^p\}\) is the multivalued form of
\(z^{p/q}+c\). Siqueira's theory supplies a Julia set, a filled Julia set, and,
at Misiurewicz parameters, a canonical orbifold metric that the correspondence
uniformly expands near the Julia set. The explicit parameters recorded in that
literature include the exact \(c=-2\) for \((4,2)\) and a numerical value for
\((5,2)\), but no \((3,2)\) parameter. We construct one in closed form and
classify minimal-postcritical Misiurewicz parameters. For \((3,2)\), the unique
minimal pair is \(c_\star=\tfrac32-\tfrac{3\sqrt3}{2}i\) and its conjugate,
with critical orbit \(0\to c_\star\to\bar c_\star\to\bar c_\star\), escaping
sibling \(\tfrac32-\tfrac{9\sqrt3}{2}i\), multiplier
\(\tfrac{3\sqrt3}{2}e^{i\pi/6}\), and reduced orbifold \((2,3,3,\infty)\).
The construction extends to every irreducible \((q+1,q)\) correspondence: an
explicit closed-form minimal parameter exists for all \(q\ge2\), with a real
parameter when \(q\ge3\) is odd and a nonreal conjugate pair when \(q\) is even.
For \(q=2\), an immediate-escape criterion certifies all \((p-1)(p-2)\)
algebraic two-step parameters as minimal Misiurewicz points for
\(3\le p\le10\), and a two-step Arb certificate covers \(p=11\). The
numerical \((5,2)\) example is upgraded to twelve exact algebraic points.
For every minimal two-step Misiurewicz parameter of every coprime \((p,q)\),
the derivative is explicitly \(r(r-1)(\omega-1)^{2}/\omega\ne0\). More
generally, Siqueira's transversality condition holds at every Misiurewicz
parameter of every coprime \((p,q)\), for every preperiod and cycle length, by
a first-order \(p\)-adic valuation argument on the critical orbit; consequently
the Multibrot-set similarity theorem applies at each such parameter. The
argument does not cover the non-coprime cases outside \((4,2)\).

## Build

```sh
latexmk -pdf manuscript.tex
```

The manuscript uses the AMS `amsart` class with `amsplain.bst` and the local
`sn-bibliography.bib`.

## Lean artifact

The machine-checked artifact is the `lean/` directory at the repository root:
42 content modules, four standalone modules, and eight `Transversality/`
modules (55 source files). `evidence_map.md` maps the
declarations cited here to the paper's claims; the full audit is described in
`lean/README.md`.

## Citation

See `CITATION.bib`.
