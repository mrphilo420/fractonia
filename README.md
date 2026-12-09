# Mathematics of unicritical correspondences

Six preprints and a Lean 4 formalization artifact for the (3,2) unicritical
correspondence and the coprime (p, q) family

> **f_c(z) = { w ∈ ℂ : (w − c)² = z³ }**

at the explicit Misiurewicz parameter **c_M = 3/2 − (3√3/2)i**.

![The classical Glynn set: the principal-root branch of z^(3/2) + c at c = −0.2](assets/glynn-classic.png)

*The classical Glynn set: the principal-root branch of z^(3/2) + c at
c = −0.2. The papers here study the full correspondence (w − c)² = z³, not
only this single branch.*

## Contents

| Path | Contents |
|---|---|
| `preprints/01_misiurewicz_32/` | 20 pages: the closed-form (3,2) Misiurewicz point and the infinite irreducible (q+1, q) family |
| `preprints/02_cusp_dimension/` | 37 pages: cuspidal symmetry, 1.22 < dim_H K(c_M) ≤ 1.71 < 2, zero area, area decay, and the autonomous 1.117 family |
| `preprints/03_crescent_criterion/` | 17 pages: reflection crescents, the two-bite reduction, and the rational (4,3) spectral criterion |
| `preprints/04_phase_transitions/` | 13 pages: the four-zone phase architecture, horizon parity, and super-unit Cantor Julia sets |
| `preprints/05_antiholomorphic_exterior/` | 12 pages: anti-holomorphic correspondences, exterior Cantor sets, and the anti-Misiurewicz point |
| `preprints/06_transversality/` | 11 pages: Siqueira’s transversality condition at every Misiurewicz parameter of every coprime p > q ≥ 2 |
| `lean/` | 55 Lean 4 source files: the root, 42 content modules, four standalone modules, and eight `Transversality/` modules |
| `COMPARATOR.md` | Human-readable paper-to-Lean map, with explicit unformalized claims |
| `comparator.json` | Machine-readable comparator manifest |
| `RELEASE_NOTES.md` | What changed in this release |
| `examples/` | Reproduction commands for the comparator, the certificates, and the Lean theorem |
| `scripts/check_comparator.py` | Reference checker for the comparator |

## What is verified

The Lean artifact is checked with Lean 4.34.0 and Mathlib
`bbcd1968ee6950abe88b85dba6995da346c4b2a8`. The audited declarations depend
only on `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.

The comparator currently records:

- 13 **formalized** rows with a saved axiom transcript;
- 2 **formalized, no saved audit** rows;
- 2 **partial** rows (the infinite family’s components and the full
  transversality theorem as a composition);
- 2 **conditional** rows (the J = K input and the transversality valuation
  core);
- 2 **abstract** rows (the zero-area and upper-bound reductions);
- 10 **not formalized** items.

The headline transversality formalization is:

```lean
theorem Transversality.cyclotomic_prime_valuation_numberField
    (p d : ℕ) [NeZero d] (hp : 2 < p) (hd : 1 < d) (hdp : d ∣ p)
    {K : Type*} [Field K] [NumberField K]
    {η : K} (hη : IsPrimitiveRoot η d) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.asIdeal ∣ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ∧
        NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 K)
```

The cyclotomic-field case analysis and its transfer to an arbitrary number
field are both kernel-checked (`Transversality/CyclotomicPrime.lean` and
`Transversality/CyclotomicPrimeTransfer.lean`). The core valuation argument
`transversality_core` is kernel-checked conditional on the cyclotomic-prime
inequality. The main dimension interval, the 1.118 non-autonomous bound, the
1.117 autonomous family, the exact principal-root set, and the
logarithmic-branch dimension gap are **not** formalized; they are supported by
the papers’ 50-digit Arb certificates and numerical audits. Do not quote them
as Lean theorems.

The general non-coprime p = 2q, η = −1 cases remain open beyond (4,2) and the
(ℓ, n) = (2,1) family, which is proved for every q ≥ 2.

## Key references

The six preprints carry their own complete bibliographies. The key external
references cited across the series are listed below; each identifier was
checked against Crossref, arXiv, or the journal on 9 December 2026.

1. C. Siqueira, *Dynamics of hyperbolic correspondences*, Ergodic Theory
   Dynam. Systems **42** (2022), no. 8, 2661–2692.
   [doi:10.1017/etds.2021.49](https://doi.org/10.1017/etds.2021.49)
2. C. Siqueira, *Hausdorff dimension of Julia sets of unicritical
   correspondences*, Proc. Amer. Math. Soc. **151** (2023), no. 2, 633–645.
   [doi:10.1090/proc/16125](https://doi.org/10.1090/proc/16125)
3. C. Siqueira, *Similarity between the Multibrot set and the Julia set of
   correspondences at Misiurewicz points*, arXiv:2509.07266 (2025).
   [arXiv:2509.07266](https://arxiv.org/abs/2509.07266)
4. C. Siqueira, *Misiurewicz points and subhyperbolicity in unicritical
   algebraic correspondences*, arXiv:2509.05682v2 (2025).
   [arXiv:2509.05682](https://arxiv.org/abs/2509.05682)
5. A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*,
   Ann. Sci. École Norm. Sup. (4) **18** (1985), 287–343.
   [doi:10.24033/asens.1491](https://doi.org/10.24033/asens.1491)
6. A. Douady and J. H. Hubbard, *A proof of Thurston’s topological
   characterization of rational functions*, Acta Math. **171** (1993),
   263–297. [doi:10.1007/BF02392534](https://doi.org/10.1007/BF02392534)
7. L. Tan, *Similarity between the Mandelbrot set and Julia sets*, Comm. Math.
   Phys. **134** (1990), 587–617.
   [doi:10.1007/BF02098448](https://doi.org/10.1007/BF02098448)
8. B. Hutz and A. Towsley, *Misiurewicz points for polynomial maps and
   transversality*, New York J. Math. **21** (2015), 297–319.
   [journal page](https://nyjm.albany.edu/j/2015/21-13.html)

## Build the preprints

All six are self-contained `amsart` papers:

```sh
make preprints
```

or individually, for example:

```sh
cd preprints/06_transversality && latexmk -pdf manuscript.tex
```

## Build the Lean artifact

```sh
cd lean
lake exe cache get   # prebuilt Mathlib for the pinned revision
lake build
```

The default build covers the 42 content modules, the three standalone
`Dimension` modules, and the eight `Transversality/` modules.
`Core/HorizonParity.lean` is a WIP standalone module and is excluded from the
default globs. A cold build without the cache is large.

## Comparator and examples

```sh
python3 scripts/check_comparator.py
```

Expected tail:

```text
PASS: all preprint paths, modules, declarations, and audits resolve
```

More reproduction commands, including the Arb/Acb transversality certificate
and a one-file Lean check, are in `examples/README.md`.

## Release notes

See `RELEASE_NOTES.md`. This is the initial public release: six preprints and
the full transversality formalization.

## Citation

See `CITATION.cff`. The paper text and figures are licensed under CC BY 4.0
(`preprints/LICENSE`); the code and Lean artifact are licensed under Apache 2.0
(`LICENSE`).

## Author

Marco C. Mandap, Bulacan State University.
