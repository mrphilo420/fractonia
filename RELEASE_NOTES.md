# Release notes

## Initial release (v1.0.0) — 9 December 2026

This is the initial public release of **Mathematics of unicritical
correspondences**, collecting six preprints and the Lean 4 formalization
artifact.

### Preprints

The release carries the complete six-paper series:

| # | Paper | Pages |
|---|---|---:|
| 01 | Explicit minimal Misiurewicz parameters for unicritical correspondences | 20 |
| 02 | Cuspidal symmetry and Hausdorff dimension for the \((3,2)\) correspondence | 37 |
| 03 | Reflection crescents and a rational spectral criterion | 17 |
| 04 | Global phase architecture and super-unit Cantor Julia sets | 13 |
| 05 | Anti-holomorphic unicritical correspondences | 12 |
| 06 | Transversality for unicritical correspondences at Misiurewicz points | 11 |

All six use the AMS `amsart` class and are self-contained. Papers 02–04 carry
their figures and certificate scripts; paper 06 carries the Arb/Acb
transversality certificate.

### Lean artifact

- **55 Lean 4 source files**: the root, 42 content modules, four standalone
  modules, and eight `Transversality/` modules.
- **Cyclotomic-prime lemma, full case analysis**:
  `Transversality.cyclotomic_prime_valuation` in
  `Transversality/CyclotomicPrime.lean` covers the non-prime-power `d`, the
  prime-power cases (including `2`-powers), and the exceptional `d = 2` case.
- **Transfer to an arbitrary number field**:
  `Transversality.cyclotomic_prime_valuation_numberField` in
  `Transversality/CyclotomicPrimeTransfer.lean`, via the base-change identity
  for `emultiplicity` and the lying-over extension of the prime.
- **Valuation core**: `Transversality.transversality_core` in
  `Transversality/Main.lean`, kernel-checked conditional on the
  cyclotomic-prime inequality.
- Pinned to Lean `4.34.0` and Mathlib
  `bbcd1968ee6950abe88b85dba6995da346c4b2a8`; audited declarations use only
  `[propext, Classical.choice, Quot.sound]`.

### Comparator

`comparator.json` and `COMPARATOR.md` now cover papers 03 and 06 as well as
01 and 02:

- 13 formalized rows with saved audits;
- 2 formalized rows without a saved audit;
- 2 partial rows;
- 2 conditional rows;
- 2 abstract rows;
- 10 not-formalized items.

`python3 scripts/check_comparator.py` passes.

### Verification

```sh
python3 scripts/check_comparator.py
python3 preprints/06_transversality/code/verify_transversality.py   # python-flint
cd lean && lake exe cache get && lake build
```

The full Lean build completed successfully (8856 jobs) under the pinned
toolchain. The paper 06 certificate reports `ALL CERTIFICATES PASSED`.

### Known interface note

The paper's lemma is stated at the level of height-one primes and `idealVal`.
`transversality_core` takes its inequality as an explicit `AddValuation`
hypothesis; passing from the height-one prime to that `AddValuation` is the
standard `HeightOneSpectrum.valuation` construction and is not part of the
lemma's statement.
