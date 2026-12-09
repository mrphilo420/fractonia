# Paper-to-Lean comparator

This file and `comparator.json` are the comparison layer between the six
public preprints and the Lean 4 artifact in `lean/`. They answer one question:
**which paper claims have a kernel-checked Lean counterpart, and which do not?**

The comparator is deliberately conservative. It does not claim that the main
dimension interval is formalized. It records the formalized controls and
reductions, and it lists the numerical and dimension-theoretic claims that
remain outside Lean.

## What this is, and what it is not

- It **is** a checked map from a paper locator to a Lean declaration, a source
  module, and (where one exists) a saved `#print axioms` transcript.
- It **is** a reference checker: `python3 scripts/check_comparator.py` verifies
  that every mapped module and declaration still exists and that every
  `formalized` row points at a saved audit.
- It is **not** a Lean kernel replay, a nanoda run, or a LeanEval comparator.
  A green run means the map is current, not that the paper's numerical
  certificates have been formalized.

## Pins

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.34.0` |
| Mathlib | `bbcd1968ee6950abe88b85dba6995da346c4b2a8` |
| Root module | `Fractonia` |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Forbidden | `sorryAx`, `native_decide`, extra axioms |

The artifact is 42 content modules, four standalone modules, and eight
`Transversality/` modules (55 Lean source files). The saved axiom audits are
`lean/axiom-audit-*.txt`; they cover the modules named in the table below. Not every module has a saved transcript; rows with no transcript are
marked explicitly.

## Formalized claims

| ID | Paper / locator | Claim | Lean declaration(s) | Module | Audit | Status |
|---|---|---|---|---|---|---|
| P01-T3.3-orbit | 01, Thm 3.3 | `c_M` is Misiurewicz; every bounded critical orbit is `0 -> c_M -> cbar_M -> cbar_M` | `Glynn.misiurewicz_point` | `Cusp/GlynnMisiurewicz.lean` | `axiom-audit-misiurewicz.txt` | **FORMALIZED** |
| P01-T3.3-chi | 01, Thm 3.3 | Reduced orbifold `chi = -5/6` | `Glynn.orbifold_chi` | `Cusp/GlynnMisiurewicz.lean` | `axiom-audit-misiurewicz.txt` | **FORMALIZED** |
| P01-T3.3-mult | 01, Thm 3.3 | Multiplier modulus `(3*sqrt(3))/2` | `Glynn.multiplier_norm` | `Cusp/GlynnMisiurewicz.lean` | `axiom-audit-misiurewicz.txt` | **FORMALIZED** |
| P01-T3.3-mult-gt1 | 01, Thm 3.3 | Multiplier modulus `> 1` | `GlynnPostcriticalSet.cMmult_gt_one` | `Cusp/GlynnPostcriticalSet.lean` | `axiom-audit-postcritical-set.txt` | **FORMALIZED** |
| P01-P4.2 | 01, Prop 4.2 | Bounded postcritical set is `{0, c_M, cbar_M}` | `GlynnPostcriticalSet.boundedPostcritical_eq` | `Cusp/GlynnPostcriticalSet.lean` | `axiom-audit-postcritical-set.txt` | **FORMALIZED** |
| P01-C4.3 | 01, Cor 4.3 | Minimal-cardinality Misiurewicz point is unique up to conjugation | `Glynn.unique_minimal_misiurewicz_32` | `Cusp/GlynnMisiurewicz.lean` | `axiom-audit-misiurewicz.txt` | **FORMALIZED** |
| P01-T5.2 | 01, Thm 5.2 | Infinite closed-form irreducible `(q+1,q)` family | `Glynn.odd_family_two_step`, `Glynn.family_orbifold_chi_le`, `Glynn.two_step_q2_omega_unique` | `Cusp/GlynnMisiurewicz.lean` | `axiom-audit-misiurewicz.txt` | **PARTIAL** |
| P02-T1.1-zero | 02, Thm 1.1 | `K_0` is the closed unit disk, `J_0` the unit circle | `GlynnZeroFilled.Filled32_zero`, `GlynnZeroFilled.frontier_Filled32_zero`, `GlynnZeroFilled.interior_Filled32_zero` | `Core/GlynnZeroFilled.lean` | none saved | **FORMALIZED, NO SAVED AUDIT** |
| P02-L3.1 | 02, Lem 3.1 | `4 <= |z|` implies `z` is not in `K_cM` | `GlynnCusp.not_mem_Filled32_of_four_le` | `Cusp/GlynnCusp.lean` | `axiom-audit-cusp.txt` | **FORMALIZED** |
| P02-T5.5-dim1 | 02, Thm 5.5 | `dim_H K_cM >= 1` | `DimLowerBound.one_le_dimH_filled32_cM` | `Dimension/DimLowerBound.lean` | none saved | **FORMALIZED, NO SAVED AUDIT** |
| P02-P3.2 | 02, Prop 3.2 | Orbifold subhyperbolicity gives `J_cM = K_cM`, conditional on `int K_cM = empty` and cited inputs | `ExternalDeps.siqueira_J_eq_K_boundary_cM` | `Companions/ExternalDeps.lean` | `axiom-audit-external-deps.txt` | **CONDITIONAL** |
| P02-T4.2 | 02, Thm 4.2 | Area cover + super-solution contraction + integrability imply zero area | `ZeroArea.area_eq_zero_of_super_solution` | `Dimension/ZeroArea.lean` | `axiom-audit-zero-area.txt` | **ABSTRACT** |
| P02-T4.3 | 02, Thm 4.3 | A finite-cover decay criterion gives an upper dimension bound | `AbstractBounds.dimH_le_of_cover_decay` | `Dimension/AbstractBounds.lean` | `axiom-audit-abstract-bounds.txt` | **ABSTRACT** |
| P02-P2.1 | 02, Prop 2.1 | `phi(t) = (t^2, c+t^3)` is a bijection and is `mu_6`-equivariant | `Uniformizer.phi_bijective` | `Companions/Uniformizer.lean` | `axiom-audit-uniformizer.txt` | **FORMALIZED** |
| P02-L5.1 | 02, Lem 5.1 | The `(q-1)`-bite crescent reduces to a two-bite crescent | `VoronoiCrescentPQ.crescentAll_eq_crescentTwo` | `Dimension/VoronoiCrescentPQ.lean` | `axiom-audit-voronoi-pq.txt` | **FORMALIZED** |
| P02-disk | 02, disk criterion | `|c| <= critParam(p/q)` implies `dim_H GPq(p,q,c) = 2` | `GlynnDisks.dimH_GPq_eq_two` | `Core/GlynnDisks.lean` | `axiom-audit-disks.txt` | **FORMALIZED** |
| P03-L5.1 | 03, Lem 5.1 | The `(q-1)`-bite crescent reduces to a two-bite crescent | `VoronoiCrescentPQ.crescentAll_eq_crescentTwo` | `Dimension/VoronoiCrescentPQ.lean` | `axiom-audit-voronoi-pq.txt` | **FORMALIZED** |
| P06-L4.4-cyclotomic | 06, Lem 4.4 (cyclotomic field) | The full case analysis in `Q(zeta_d)`: non-prime-power `d`, prime powers, and `d=2` | `Transversality.cyclotomic_prime_valuation` | `Transversality/CyclotomicPrime.lean` | `axiom-audit-transversality.txt` | **FORMALIZED** |
| P06-L4.4 | 06, Lem 4.4 | For `eta` of order `d \| p`, `p > 2`, some prime `v \| p` satisfies `v(eta-1) < v(p)` | `Transversality.cyclotomic_prime_valuation_numberField` | `Transversality/CyclotomicPrimeTransfer.lean` | `axiom-audit-transversality.txt` | **FORMALIZED** |
| P06-T4.5-core | 06, Thm 4.5 (valuation core) | Seam factorization + valuation estimates give `w'(a) != 0`, conditional on `v(eta-1) < v(p)` | `Transversality.transversality_core` | `Transversality/Main.lean` | `axiom-audit-transversality.txt` | **CONDITIONAL** |
| P06-T4.5 | 06, Thm 4.5 | `w'(a) != 0` at every Misiurewicz parameter of every coprime `(p,q)` | `Transversality.transversality_core` + `Transversality.cyclotomic_prime_valuation_numberField` | `Transversality/Main.lean` | `axiom-audit-transversality.txt` | **PARTIAL** |

### Status meanings

- **FORMALIZED** — a Lean declaration exists, the named module is in the
  artifact, and a saved audit transcript exists.
- **FORMALIZED, NO SAVED AUDIT** — the Lean declaration exists in source, but
  this snapshot has no saved `#print axioms` transcript for that module.
- **PARTIAL** — several components are formalized, but the paper's full
  theorem is not a single Lean declaration.
- **CONDITIONAL** — the Lean theorem is proved from explicit hypotheses or
  named external axioms; it is not unconditional.
- **ABSTRACT** — Lean proves the general reduction, not the paper's specific
  numerical inputs.
- **NOT FORMALIZED** — no Lean counterpart; listed below.

## Not formalized

These are load-bearing paper claims with no Lean counterpart. They must not be
quoted as formalized.

| ID | Paper | Claim | Why it is outside Lean |
|---|---|---|---|
| P01-P5.4 | 01 | Exact classification for `q=2`, `3<=p<=10`, and the twelve `(5,2)` points | No Lean declaration for the classification table; only the general two-step and minimality components are formalized |
| P01-full-family | 01 | Full infinite irreducible `(q+1,q)` theorem and irreducibility criterion | Only the two-step structure, orbifold bound, and `q=2` root uniqueness are separate Lean lemmas |
| P02-T1.1-interval | 02 | `1.119 <= dim_H J_cM = dim_H K_cM <= 1.71 < 2`, zero area, and `O(0.8200^n)` area decay | The interval, specific certificates, and decay constant are not formalized; Lean gives the abstract reductions and `dim_H K_cM >= 1` only |
| P02-T5.6 | 02 | `dim_H K_c >= 1.118` on the `10^-3` non-autonomous ball | 50-digit Arb certificate, not a Lean proof |
| P02-T5.7 | 02 | `dim_H K_c >= 1.117` on the `5*10^-3` autonomous ball | 50-digit Arb ring cover; the `W_2` audit is numerical |
| P02-T6.3 | 02 | `K^prin_cM = {0, c_M, cbar_M, -3}` | No Lean declaration for the exact four-point classification |
| P02-T6.4 | 02 | `0.669 <= dim_H K^log_cM <= ... < 0.9116` | Logarithmic-branch dimension gap is not formalized |
| P02-certificates | 02 | Twin-cusp, three-term, edge-matrix, and family certificates | Arb/Acb computations, reproduced by the paper's `code/` verifiers, not Lean proofs |
| P04-phase | 04 | Four-zone phase architecture, horizon parity dichotomy, and super-unit Cantor Julia sets | No Lean counterpart in this snapshot |
| P05-anti | 05 | Anti-holomorphic exterior Cantor theorem and anti-Misiurewicz point | The artifact formalizes holomorphic controls only; the anti-holomorphic results are not formalized |

## Audit caveats

1. **No saved audit for two rows.** `Core/GlynnZeroFilled.lean` and
   `Dimension/DimLowerBound.lean` contain the named theorems, but this snapshot
   does not include a saved `#print axioms` transcript for them. Do not upgrade
   those rows to `FORMALIZED` without running and saving the audit.
2. **Conditional J=K.** `ExternalDeps.siqueira_J_eq_K_boundary_cM` takes
   `hint : interior (Filled32 cM) = empty` and uses the named external inputs
   recorded in `axiom-audit-external-deps.txt`.
3. **Pinned build.** The full artifact now builds under the pinned Lean
   4.34.0 / Mathlib `bbcd1968`; the earlier 4.36-harness exceptions for
   `Companions/UniformizerPQ.lean` and `Dimension/VoronoiCrescentPQ.lean` no
   longer apply.
4. **Build caveat.** `lake build` may report a stale `lake-manifest.json` or a
   Mathlib revision mismatch. The artifact's `lean/README.md` records the
   verified build route (`lake exe cache get` then `lake build`) and the
   `lake update mathlib` recovery. A clean build is not claimed by this
   comparator.

## Updating the map

1. Edit the claim in the paper and the corresponding row in `comparator.json`.
2. Keep `COMPARATOR.md` and `comparator.json` in sync.
3. Run:

```sh
python3 scripts/check_comparator.py
```

The checker fails if a module, declaration, audit, or preprint path is missing,
or if a `formalized` row has no saved audit. It does not type-check Lean.

## Files

- `comparator.json` — machine-readable map.
- `scripts/check_comparator.py` — reference checker.
- `lean/formalization.yaml` — the artifact's selected headline declarations.
- `lean/THEOREMS.md` — exact Lean statements.
- `lean/MODULE_MAP.md` — module/declaration map.
- `lean/axiom-audit-*.txt` — saved axiom transcripts.
