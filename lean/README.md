# Lean 4 artifact

55 Lean 4 source files: the root `Fractonia.lean`, 42 content modules in its
import closure, four standalone modules (`Core/HorizonParity.lean`,
`Dimension/PeriodicCylinder.lean`, `Dimension/CylinderCounting.lean`, and
`Dimension/Freeness.lean`), and
eight transversality modules (`Transversality/Core.lean`,
`Transversality/Integrality.lean`, `Transversality/Main.lean`,
`Transversality/CyclotomicNorm.lean`, `Transversality/NormValuation.lean`,
`Transversality/CyclotomicPrime.lean`,
`Transversality/CyclotomicPrimeTransfer.lean`, and
`Transversality/P2QEtaMinusOne.lean`), organized
by topic in `Core/`, `Cusp/`, `Dimension/`, `Asymptotics/`, `Companions/`, and
`Transversality/`. The formalization covers the algebraic and geometric controls
around the `(3,2)` correspondence at
\[
  c_M=\frac32-\frac{3\sqrt3}{2}i .
\]

The default `lake build` covers the 42-module artifact, the three standalone
`Dimension` modules, and the eight transversality modules; `Core/HorizonParity.lean` is a WIP standalone module and
is excluded from the default globs until its 4.34 port is finished. The build
uses Lean 4.34.0 with the Mathlib commit `bbcd…` below.

## What is checked

| module | result |
|---|---|
| `Core/GlynnZeroFilled.lean` | the `c=0` control: `Filled32 0 = closedBall 0 1`, frontier `= sphere 0 1`, interior `= ball 0 1` |
| `Core/ZoneOnePQ.lean` | general `(p,q)` parameter loci `Mpq`, `MpqPrin`, `MpqLog`, radial thresholds `rStar`, `cSn`, `cMax`; zone-1 disk invariance and `dimH K_{p,q,c} = 2`; escape and compactness |
| `Dimension/VoronoiCrescentPQ.lean` | the `(q-1)`-bite to 2-bite Voronoi reduction; sibling escape; `(ψ_m(w))^p = (w-c)^q`; branch injectivity for indices in `[0,p)`; disjoint branch images |
| `Core/GlynnDisks.lean` | invariant disk; `critParam_max`: `r - r^P ≤ c_P` (H4 maximality); `dimH (GPq p q c) = 2` for `‖c‖ ≤ c_P` (H4, general `p/q`); the `(3,2)` corollary for `‖c‖ ≤ 4/27`; the real-`c<0` half-plane disk `c^2 + r^3 ≤ r^2` and `dimH (GPq 3 2 c) = 2` for real `c ∈ [-2/(3√3), 0)` (stronger endpoint) |
| `Cusp/GlynnCusp.lean` | `0`, `c_M`, `c̄_M` lie in `Filled32 cM`; escape bound `4 ≤ ‖z‖ ⇒ z ∉ Filled32 cM`; `K_{c_M}` is compact and closed (`isCompact_Filled32_cM`, `isClosed_Filled32_cM`); the escaping sibling `3/2 - (9√3/2)i` is excluded |
| `Cusp/GlynnPostcritical.lean` | the children of `c_M` and `c̄_M` are `c̄_M` and the escaping sibling; every bounded forward orbit of `0` stays in `{0, c_M, c̄_M}` |
| `Cusp/GlynnMisiurewicz.lean` | the paper-01 headline module: two-step ansatz, escape bound, unique bounded critical orbit, postcritical minimality, orbifold `χ = -5/6`, and the complex multiplier `(3√3/2)e^{iπ/6}` with `branchMap_repelling` |
| `Cusp/GlynnPostcriticalSet.lean` | the full bounded critical orbit is exactly `{0, c_M, c̄_M}`; the nonzero bounded postcritical set is `{c_M, c̄_M}`; it is finite; no forward orbit of `0` returns to `0`; the fixed-point multiplier has modulus `3√3/2 > 1` |
| `Transversality/Main.lean` | the transversality core: seam factorization, orbit integrality, `v(D_j) ≥ v(p)`, `V_j ≡ 1 mod p`, and `transversality_core`; **conditional** on the cyclotomic-prime hypothesis `v(η-1) < v(p)` |
| `Transversality/CyclotomicNorm.lean` | the cyclotomic norm arithmetic: `Φ_d(1)=1` for non-prime-power `d`, `Φ_{p^{k+1}}(1)=p`, the norm of `ζ-1`, and associated primitive-root differences |
| `Transversality/NormValuation.lean` | the ported norm--valuation bridge: `idealVal`, `idealVal_natCast_eq_ramificationIdxNat`, `padicValNat_natAbs_norm_eq_sum_inertiaDegNat`, and the unique-prime specialization |
| `Transversality/CyclotomicPrime.lean` | the full cyclotomic-prime lemma in `ℚ(ζ_d)`: the unique-prime bridge `primesOverNat_eq_singleton_of_ncard`; `cyclotomic_prime_power_valuation_of_norm` and its odd (`cyclotomic_prime_power_valuation`) and `2`-power (`cyclotomic_prime_power_valuation_two`) specializations; the unit-case helpers; and `cyclotomic_prime_valuation` for every `d > 1`, `d ∣ p`, `p > 2` |
| `Transversality/CyclotomicPrimeTransfer.lean` | the passage to a general number field: `idealValOfSpan_algebraMap` and `NumberField.idealVal_algebraMap` (`idealVal v (algebraMap x) = e(v/w) * idealVal w x`), `idealVal_algebraMap_lt`, the lying-over extension, and `cyclotomic_prime_valuation_numberField` |
| `Transversality/P2QEtaMinusOne.lean` | the non-coprime `(2q,q)`, `(ℓ,n)=(2,1)`, `η=-1` theorem: `p2q_eta_minus_one_derivative_ne_zero`, proved from the cubic orbit equation, the derivative factorization, the Bézout identity for the resultant `θ²ξ²(θ²+11θξ-ξ²)`, and `no_root_of_unity_quadratic` |
| `Dimension/GlynnDimension.lean` | the tangent obstruction; the non-real multiplier; the `120°` symmetry; reduction of the no-single-arc theorem to geometric inputs (the unconditional hand proof is in paper 02) |
| `Core/GlynnLogZero.lean` | the log branch at `c_M`: `GLog cM cMfixed = cMfixed`, exact `cpow` values, `0 ∉ GLog cM` |
| `Dimension/Ratio.lean` | a limit in `ℂ` of real numbers is real, the core of the ratio step |
| `Dimension/ZeroArea.lean` | the abstract measure-zero reduction: area cover + super-solution contraction + integrability give `volume K = 0`; conditional on those inputs, standard axioms only |
| `Dimension/AbstractBounds.lean` | the finite-sum \(L_s\) perturbation inequality and a finite-cover criterion for \(\dim_H\le s\); abstract, standard axioms only |
| `Dimension/Freeness.lean` | the base-3 fingerprint arithmetic behind the freeness lemma: `fpSum`, the append recursion, and `fingerprint_injective` (distinct digit lists in `{0,1,2}` have distinct fingerprints); the Puiseux leading-coefficient step is not formalized |
| `Dimension/UnitCircleDimension.lean` | `dimH (Metric.sphere (0 : ℂ) 1) = 1`; the geometric half of the `c=0` calibration |
| `Companions/Uniformizer.lean` | the normalization surface `(w-c)^2=z^3`: `phi(t)=(t^2,c+t^3)` is a bijection, `μ_6` acts by deck transformations, freely off the cusp |
| `Companions/UniformizerPQ.lean` | general `(p,q)` Bézout uniformization, `μ_{pq}` deck action, `μ_p` dynamical symmetry, `μ_q` target symmetry, `D_{p-q}` parameter symmetry, conjugation, and the integer Multibrot corollary |
| `Companions/Dendrite.lean` | dendrite intersection theorem: preconnected, connected, and continuum intersections are connected; reproved from the PaperLib/Nadler separation argument |
| `Companions/WriteupLemmas.lean` | the `c=-1/5` writeup: principal-root fixed point, differentiability, derivative norm, and the disk reduction of Theorem 5 |
| `Companions/WindingLift*.lean` | the cyclic cover of a simple loop: preimage equality, fiber identification, and `gcd(m,q)` connected components (`components_card`); the coprime case is connected |

### Additional finite-constant check

`Dimension/PeriodicCylinder.lean` checks the finite constants behind the
periodic-cylinder note:

- `‖cbar - c‖ = 3√3`;
- `(3√3)/2 < 3` and `1 < (3√3)/2`;
- `(3/2) log 3 / log ((3√3)/2) > 1.46`.

It is checked in the Lean 4.34.0 / Mathlib `bbcd…` build and in the 4.36
harness. The module is **not** imported by `Fractonia.lean`, so it is not part
of the 42-module audit. The measure-theoretic periodic-cylinder lemma (Bernoulli
measure, Koebe distortion, local dimension) is not formalised.

`Dimension/UnitCircleDimension.lean` proves
`dimH (Metric.sphere (0 : ℂ) 1) = 1`, the geometric half of the `c = 0`
calibration (the arithmetic side is `GlynnDimension.zero_model_simon_formula`);
the remaining step there is identifying the correspondence's `J_0` with the
unit circle. The audit is `axiom-audit-unit-circle.txt`; the module is imported
by `Fractonia.lean`.

`Dimension/CylinderCounting.lean` is a standalone, correspondence-independent
package for the counting step behind the dimension bounds:
`dimH_le_of_count_cover` and its bounded form
`dimH_le_of_count_cover_bounded` (a cover by `N n` sets of diameter `r n` with
`N n * r n ^ d → 0`, resp. eventually bounded, gives `dimH ≤ d`), the
geometric forms `dimH_le_of_geometric_cover` (`N n ≤ C ρⁿ`, `r n = θⁿ`,
`ρ θ^d < 1`) and `dimH_le_of_geometric_cover_le` (the critical case
`ρ θ^d ≤ 1`), the mass-distribution principle `le_dimH_of_diam_bound` with its
classical ball form `le_dimH_of_ball_bound`, and
`dimH_iUnion_le_of_forall_le` (the countable-union dimension gap). The bounded
form covers the middle-thirds Cantor set at `d = log 2 / log 3`, where the
cylinder sum is constant rather than tending to zero. It is **not** imported
by `Fractonia.lean`, so it is not part of the audited 42-module closure; it was
checked in both the 4.34.0 and 4.36 harnesses. The audit is
`axiom-audit-cylinder-counting.txt` (9 declarations, standard axioms).

`Companions/UniformizerPQ.lean` was compiled and axiom-audited under Lean
4.34.0 / Mathlib `bbcd…`, and also in the 4.36 harness. It is imported by
`Fractonia.lean`, so it is covered by the 4.34 `lake build`. The audit is in
`axiom-audit-uniformizer-pq.txt`.

`Dimension/VoronoiCrescentPQ.lean` is imported by `Fractonia.lean` together
with its dependency `Core.ZoneOnePQ.lean`. It proves the `(q-1)`-bite to 2-bite
reduction, sibling escape, the inverse-branch equation, branch injectivity for
indices in `[0, p)`, and disjointness of distinct branch images. The audit is
`axiom-audit-voronoi-pq.txt`. It is compiled in the 4.34.0 build and the 4.36
harness; the full 4.34.0 `lake build` passes.

The module-by-module map is `MODULE_MAP.md`; the exact statements of the
audited declarations are in `THEOREMS.md`. The axiom audits are
`axiom-audit-dimension.txt`, `axiom-audit-misiurewicz.txt`,
`axiom-audit-cusp.txt`, `axiom-audit-postcritical-set.txt`,
`axiom-audit-zero-area.txt`, `axiom-audit-abstract-bounds.txt`,
`axiom-audit-wave.txt`, `axiom-audit-green.txt`, `axiom-audit-disks.txt`,
`axiom-audit-external-deps.txt`, `axiom-audit-uniformizer.txt`,
`axiom-audit-uniformizer-pq.txt`, `axiom-audit-voronoi-pq.txt`,
`axiom-audit-zone-one-pq.txt`, `axiom-audit-cylinder-counting.txt`,
`axiom-audit-unit-circle.txt`, `axiom-audit-writeup.txt`,
`axiom-audit-p2q-eta-minus-one.txt`, and `axiom-audit-freeness.txt`. The
`external-deps` audit records the named external axioms; the boundary-form
consequences take `hint : interior K = ∅` explicitly and are not axioms.

## Module groups

- **Core correspondence** — `GlynnCorrespondence`, `GlynnDeriv`, `GlynnDisks`,
  `GlynnEscape`, `GlynnFamily`, `GlynnFold`, `GlynnLog`, `GlynnLogZero`,
  `GlynnMultiplier`, `GlynnRational`, `GlynnSymmetry`, `GlynnZero`,
  `GlynnZeroFilled`.
- **Cusp and Misiurewicz** — `GlynnCusp`, `GlynnMisiurewicz`,
  `GlynnPostcritical`, `GlynnPostcriticalSet`.
- **Dimension and tangent** — `DimLowerBound`, `GlynnDimension`, `Ratio`,
  `ExponentLimits`, `ExponentLimitsGreen`, `ExponentLimitsLog`,
  `ExponentLimitsTail`.
- **Asymptotics and p-adic** — `PadicGrowth`, `WaveLaw`, `WaveLawExt`.
- **Foundations and geometric companions** — `ExternalDeps`, `JuliaCover`,
  `JuliaSymmetry`, `RiemannCover`, `RiemannSlice`, `Sheets`, `Uniformizer`,
  `UniformizerPQ`, `WriteupLemmas`.

The module names carry the directory prefix (`Core.GlynnCusp`, etc.); the
imports were rewritten to match. The saved `axiom-audit-*.txt` files record the
modules that were rechecked; not every module in the table has a saved audit.

## Verification

- Lean `4.34.0`
- Mathlib commit `bbcd1968ee6950abe88b85dba6995da346c4b2a8`
- Audited declarations depend only on
  `[propext, Classical.choice, Quot.sound]`
- No `sorryAx`
- The theorems using `ExternalDeps.siqueira_connected` or
  `ExternalDeps.hurewicz_wallman` are conditional on named axioms; the
  boundary-form consequences take `hint : interior K = ∅` as an explicit
  hypothesis and audit to standard axioms

The verified run used a pinned Mathlib checkout at the commit above. With that
checkout at `$MATHLIB`:

```sh
export LEAN_PATH="$(find "$MATHLIB/.lake/packages" -maxdepth 6 -type d \
  -path '*/.lake/build/lib/lean' | tr '\n' ':')$MATHLIB/.lake/build/lib/lean:."
lean -R . -o Cusp/GlynnPostcriticalSet.olean Cusp/GlynnPostcriticalSet.lean
```

The audit output is the `#print axioms` block at the bottom of each checked
module.

## Build

The Lake project builds successfully with Lean `4.34.0` and the pinned Mathlib
commit above:

```sh
lake build
# Build completed successfully (8847 jobs)
```

`Core/HorizonParity.lean` is a WIP standalone module and is excluded from the
default globs until its 4.34 port is finished; it can be built separately with
`lake build Core.HorizonParity`. The earlier `4.34.0-rc2` Lake binary crashed
with `RC=133` on this machine; the stable `4.34.0` final release is used
instead.

A fresh checkout still needs a Mathlib checkout and its dependencies:

```sh
lake exe cache get
lake build
```

Mathlib is large; if precompiled cache files are unavailable, the first build
compiles it from source. The `LEAN_PATH` command above is a lighter fallback
for checking individual modules against an existing Mathlib build.

## What is not formalized

The McMullen-type equality \(\dim_H J_{c_M}=t_c\) is **not** formalized, and
the paper does not claim it: McMullen's 2000 theorem is for geometrically
finite rational maps, not for this correspondence. The proved dimension
interval is \(1.22 < \dim_H K_{c_M} \le 1.71\); the edge-refined GDMS still
supplies the uniform \(1.118\) and \(1.117\) bounds. The pressure zero, the
Gibbs measure, the Poincaré-series abscissa, and the Hausdorff-dimension lower
bound are not in Mathlib. The artifact checks the finite hypothesis at `c_M`,
not the equality.
