# Theorem statements

The exact Lean statements of the audited declarations. Proofs are in the
listed modules; the `#print axioms` audits are in `axiom-audit-*.txt`. This
catalogue is a selection of headline declarations, not the complete
72-declaration audit of `Cusp/GlynnMisiurewicz.lean`; the complete list is
`axiom-audit-misiurewicz.txt`.

## `boundedPostcritical_eq`

`Cusp/GlynnPostcriticalSet.lean`

```lean
theorem boundedPostcritical_eq :
    BoundedPostcritical cM = ({0, cM, cMfixed} : Set ℂ)
```

`BoundedPostcritical` includes `0`. The paper's \(P_c^{\mathrm b}\) is the
nonzero subset \(\{c_M,\bar c_M\}\), characterized by `postcritical_two`.

## `postcritical_two`

`Cusp/GlynnMisiurewicz.lean`

```lean
theorem postcritical_two :
    {x : ℂ | ∃ u : ℕ → ℂ, u 0 = c ∧ IsOrbit u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) ∧
      ∃ n, u n = x} = ({c, cbar} : Set ℂ)
```

## `minimality_card`

```lean
theorem minimality_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℂ}
    (hmis : IsMisiurewicz p q c) :
    ¬ {x : ℂ | ∃ v : ℕ → ℂ, v 0 = c ∧ IsOrbitAtPQ p q c v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} ⊆ ({c} : Set ℂ)
```

This is the non-containment half of the minimality. The step \(c\in P_c^{\mathrm b}\),
and hence the conclusion that the set has at least two points, is hand-proved;
`IsMisiurewicz` omits the uniqueness clause.

## `boundedPostcritical_finite`

`Cusp/GlynnPostcriticalSet.lean`

```lean
theorem boundedPostcritical_finite : (BoundedPostcritical cM).Finite
```

## `no_return_to_zero`

`Cusp/GlynnPostcriticalSet.lean`

```lean
theorem no_return_to_zero {u : ℕ → ℂ} (h0 : u 0 = 0)
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1))) :
    ∀ n, 0 < n → u n ≠ 0
```

## `critical_orbit_strictly_preperiodic`

`Cusp/GlynnPostcriticalSet.lean`

```lean
theorem critical_orbit_strictly_preperiodic :
    Branch32 cM 0 cM ∧ Branch32 cM cM cMfixed ∧ Branch32 cM cMfixed cMfixed ∧
    (∀ u : ℕ → ℂ, u 0 = 0 → (∀ n, Branch32 cM (u n) (u (n + 1))) →
      ∀ n, 0 < n → u n ≠ 0)
```

## `cMmult_gt_one`

`Cusp/GlynnPostcriticalSet.lean`

```lean
theorem cMmult_gt_one : 1 < ‖cMmult‖
```

## `Filled32_zero`

`Core/GlynnZeroFilled.lean`

```lean
theorem Filled32_zero : Filled32 0 = Metric.closedBall 0 1
```

## `frontier_Filled32_zero`

`Core/GlynnZeroFilled.lean`

```lean
theorem frontier_Filled32_zero : frontier (Filled32 0) = Metric.sphere 0 1
```

## `interior_Filled32_zero`

`Core/GlynnZeroFilled.lean`

```lean
theorem interior_Filled32_zero : interior (Filled32 0) = Metric.ball 0 1
```

## `not_mem_Filled32_of_four_le`

`Cusp/GlynnCusp.lean`

```lean
theorem not_mem_Filled32_of_four_le {z : ℂ} (hz : 4 ≤ ‖z‖) :
    z ∉ Filled32 cM
```

## `escaping_postcritical_not_mem`

`Cusp/GlynnCusp.lean`

```lean
theorem escaping_postcritical_not_mem :
    ((3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I) ∉ Filled32 cM
```

## `forward_orbit_trichotomy`

`Cusp/GlynnPostcritical.lean`

```lean
theorem forward_orbit_trichotomy {u : ℕ → ℂ} (h0 : u 0 = 0)
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1)))
    (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∀ n, u n = 0 ∨ u n = cM ∨ u n = cMfixed
```

## `cM_no_real_tangent`

`Dimension/GlynnDimension.lean`

```lean
theorem cM_no_real_tangent {z : ℂ} (hz : z ≠ 0) :
    cMmult * z ∉ Submodule.span ℝ ({z} : Set ℂ)
```

## `real_of_tendsto_ratio`

`Dimension/Ratio.lean`

```lean
theorem real_of_tendsto_ratio
    (M : ℕ → ℝ) (Λ : ℂ)
    (h : Tendsto (fun n : ℕ => ((M (n + 1) : ℂ) / (M n : ℂ))) atTop (𝓝 Λ)) :
    ∃ r : ℝ, Λ = (r : ℂ)
```

## `critParam_isMax`

`Core/GlynnDisks.lean`

```lean
theorem critParam_isMax (P : ℝ) (hP1 : 1 < P) :
    IsMaxOn (fun r : ℝ => r - r ^ P) (Set.Ici 0) (critRadius P)
```

## `critParam_max`

```lean
theorem critParam_max (P : ℝ) (hP1 : 1 < P) :
    ∀ r : ℝ, 0 ≤ r → r - r ^ P ≤ critParam P
```

## `disk_subset_branch_GPq`

`Core/GlynnDisks.lean`

```lean
theorem disk_subset_branch_GPq (p q : ℕ) (hq : 0 < q) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hc : ‖c‖ + r ^ ((p : ℝ) / (q : ℝ)) ≤ r) :
    Metric.closedBall 0 r ⊆ GPq p q c
```

## `dimH_GPq_eq_two`

```lean
theorem dimH_GPq_eq_two (p q : ℕ) (hq : 0 < q) (hpq : 1 < (p : ℝ) / (q : ℝ))
    (c : ℂ) (hc : ‖c‖ ≤ critParam ((p : ℝ) / (q : ℝ))) :
    dimH (GPq p q c) = 2
```

## `disk_invariant_of_halfplane`

`Core/GlynnDisks.lean`

```lean
theorem disk_invariant_of_halfplane
    (g : ℂ → ℂ) (c r : ℝ) (hc : c < 0) (hr : 0 ≤ r)
    (hspec : ∀ z, ‖g z - c‖ ^ 2 = ‖z‖ ^ 3)
    (hhalf : ∀ z, 0 ≤ (g z - c).re)
    (hineq : c ^ 2 + r ^ 3 ≤ r ^ 2) :
    ∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ r
```

## `dimH_GPq_three_halves_eq_two_real_neg`

```lean
theorem dimH_GPq_three_halves_eq_two_real_neg
    (c : ℝ) (hc_lo : -(2 / (3 * Real.sqrt 3)) ≤ c) (hc_neg : c < 0) :
    dimH (GPq 3 2 (c : ℂ)) = 2
```

## `disk_subset_GPq_concrete`

`Companions/WriteupLemmas.lean`

```lean
theorem disk_subset_GPq_concrete
    (z0 : ℂ)
    (hcubic : (z0 - (-1 / 5 : ℂ)) ^ 2 = z0 ^ 3)
    (hre : 0 < (z0 - (-1 / 5 : ℂ)).re)
    (hx1 : -(1624 / 10000 : ℝ) ≤ z0.re) (hx2 : z0.re ≤ -(1623 / 10000 : ℝ))
    (hy1 : (618 / 10000 : ℝ) ≤ z0.im) (hy2 : z0.im ≤ (619 / 10000 : ℝ))
    (hz0 : ‖z0‖ ≤ (1738 / 10000 : ℝ)) :
    Metric.closedBall z0 (1 / 20) ⊆ GPq 3 2 (-1 / 5 : ℂ)
```

The rational box and the norm bound are the Arb-certified location of `z0`
(python-flint `arb`, 200 bits);
`hcubic` and `hre` are the algebraic fixed-point data. The disk cut-avoidance
and modulus bound are derived from the box and norm lemmas above.

## `disk_subset_GPq_of_bounds`

```lean
theorem disk_subset_GPq_of_bounds
    (c z0 : ℂ) (r R C : ℝ)
    (hr : 0 ≤ r)
    (hcubic : (z0 - c) ^ 2 = z0 ^ 3) (hre : 0 < (z0 - c).re)
    (hIm : ∀ z : ℂ, ‖z - z0‖ ≤ r → 0 < (z ^ 3).im)
    (hR : ∀ z : ℂ, ‖z - z0‖ ≤ r → ‖z‖ ≤ R)
    (hC : (3 / 2) * Real.sqrt R ≤ C) (hC1 : C ≤ 1) :
    Metric.closedBall z0 r ⊆ GPq 3 2 c
```

## `norm_deriv_glynnMapPq`

```lean
theorem norm_deriv_glynnMapPq (c z : ℂ) (hz : z ^ 3 ∈ Complex.slitPlane) :
    ‖deriv (glynnMapPq 3 2 c) z‖ = (3 / 2) * Real.sqrt ‖z‖
```

## `glynnMapPq_eq_of_sq`

```lean
theorem glynnMapPq_eq_of_sq {c z w : ℂ} (h : w ^ 2 = z ^ 3) (hre : 0 < w.re)
    (hwc : w = z - c) : glynnMapPq 3 2 c z = z
```

## `Uniformizer.phi_bijective`

`Companions/Uniformizer.lean`

```lean
def Sigma (c : ℂ) : Type := {p : ℂ × ℂ // (p.2 - c) ^ 2 = p.1 ^ 3}

def phi (c : ℂ) (t : ℂ) : Sigma c :=
  ⟨(t ^ 2, c + t ^ 3), by ring⟩

theorem phi_bijective (c : ℂ) : Function.Bijective (phi c)
```

The inverse chart is `z^2/(w-c)` away from the cusp; the cusp `(0,c)` is the
image of `t=0`.

## `Uniformizer.phi_equivariant`

```lean
def T (c ζ : ℂ) (p : Sigma c) : Sigma c :=
  ⟨(ζ ^ 2 * p.val.1, c + ζ ^ 3 * (p.val.2 - c)), by ...⟩

theorem phi_equivariant (c ζ t : ℂ) :
    T c ζ (phi c t) = phi c (ζ * t)
```

## `Uniformizer.T_six` and `T_eq_self`

```lean
theorem T_six (c ζ : ℂ) (hζ : ζ ^ 6 = 1) (p : Sigma c) :
    T c ζ (T c ζ (T c ζ (T c ζ (T c ζ (T c ζ p))))) = p

theorem T_eq_self {c ζ : ℂ} {p : Sigma c}
    (hp : p.val.1 ≠ 0) (h : T c ζ p = p) : ζ = 1
```

Thus `μ_6` acts on `Σ_c` by deck transformations, and the action is free off
the cusp.

## `UniformizerPQ.phiPQ_bijective`

`Companions/UniformizerPQ.lean`

```lean
def SigmaPQ (p q : ℕ) (c : ℂ) : Type :=
  {x : ℂ × ℂ // (x.2 - c) ^ q = x.1 ^ p}

def phiPQ (p q : ℕ) (c t : ℂ) : SigmaPQ p q c :=
  ⟨(t ^ q, c + t ^ p), by simp [← pow_mul, Nat.mul_comm]⟩

theorem phiPQ_bijective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (c : ℂ) :
    Function.Bijective (phiPQ p q c)
```

The Bézout inverse is `z^a (w-c)^b` with `a p + b q = 1`.

## `UniformizerPQ.Kpq_param_rotate`

```lean
theorem Kpq_param_rotate {p q : ℕ} (hpq : q < p) {η : ℂ}
    (hη : η ^ (p - q) = 1) (c z : ℂ) :
    η * z ∈ GlynnDisks.Kpq p q (η * c) ↔ z ∈ GlynnDisks.Kpq p q c
```

This is the \(D_{p-q}\)-parameter symmetry of the \((p,q)\) filled set.

## `UniformizerPQ.multibrot_parameter_rotate`

```lean
theorem multibrot_parameter_rotate {d : ℕ} (hd : 2 ≤ d) {η c z : ℂ}
    (hη : η ^ (d - 1) = 1) :
    (η * z) ^ d + η * c = η * (z ^ d + c)
```

The integer Multibrot is the `q = 1` case. The critical orbit rotates by `η`:

```lean
theorem multibrot_critical_orbit_rotate {d : ℕ} (hd : 2 ≤ d) {η c : ℂ}
    (hη : η ^ (d - 1) = 1) (n : ℕ) :
    η * ((fun z : ℂ => z ^ d + c)^[n] 0) =
      ((fun z : ℂ => z ^ d + η * c)^[n] 0)
```

## `Glynn.misiurewicz_point`

`Cusp/GlynnMisiurewicz.lean`

With `c = 3/2 - (3√3/2)i` and `cbar = 3/2 + (3√3/2)i`:

```lean
theorem misiurewicz_point :
    (∃ u : ℕ → ℂ, u 0 = 0 ∧ IsOrbit u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M)) ∧
    (∀ u : ℕ → ℂ, u 0 = 0 → IsOrbit u →
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
        u 1 = c ∧ u 2 = cbar ∧ ∀ k, 2 ≤ k → u k = cbar) ∧
    c ≠ cbar ∧ (0 : ℂ) ≠ cbar
```

`IsOrbit u` means `∀ n, Branch c (u n) (u (n + 1))`, so no branch of
`z^(3/2)` is chosen. The statement says there is a bounded orbit and every
bounded orbit from `0` is `0 → c → cbar → cbar`.

## `Glynn.bounded_orbit`

```lean
theorem bounded_orbit {u : ℕ → ℂ} (h0 : u 0 = 0) (hu : IsOrbit u)
    (hbdd : ∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) :
    u 1 = c ∧ u 2 = cbar ∧ ∀ k, 2 ≤ k → u k = cbar
```

This is the uniqueness half of `misiurewicz_point`.

## `Glynn.branchMap_hasDerivAt`

```lean
noncomputable def branchMap (z : ℂ) : ℂ := c + z * Complex.sqrt z

lemma branchMap_hasDerivAt :
    HasDerivAt branchMap (((3 / 2 : ℝ) : ℂ) * tbar) cbar
```

`tbar = cbar^(1/2)` is the principal square root; the derivative is
`(3/2) tbar = (3√3/2) e^(iπ/6)`.

## `Glynn.branchMap_repelling`

```lean
theorem branchMap_repelling : IsRepellingFixedPoint branchMap cbar
```

`IsRepellingFixedPoint f z` means `f z = z` and `1 < ‖deriv f z‖`. The
complex multiplier is `(3√3/2)e^(iπ/6)`, of modulus `3√3/2 > 1`.

## `GlynnCusp.isCompact_Filled32_cM`

`Cusp/GlynnCusp.lean`

```lean
theorem isCompact_Filled32_cM : IsCompact (Filled32 cM)
```

The proof identifies `Filled32 c` with the `n = 1` bounded-orbit set
`GlynnCorrespondence.K 1 c` and reuses `GlynnEscape.K_compact`.

## `GlynnCusp.isClosed_Filled32_cM`

```lean
theorem isClosed_Filled32_cM : IsClosed (Filled32 cM)
```

This is the closedness input for the boundary-form theorem in `ExternalDeps`.

## `ExternalDeps.glynn_subset_julia_cM`

`Companions/ExternalDeps.lean`

```lean
theorem glynn_subset_julia_cM (hint : interior (Filled32 cM) = ∅) :
    GlynnSet cM ⊆ frontier (Filled32 cM)
```

The conclusion is the **boundary form** `G ⊆ ∂K`, not the paper's
`G ⊆ J`. The paper's weaker statement follows from `GlynnSet_subset_Filled32`
plus the cited `J = K`; it does not need `hint`. Empty interior is an explicit
hypothesis, not a consequence of `J = K`.

## `ExternalDeps.dim000_cM`

```lean
theorem dim000_cM
    (hl2 : L2At cM)
    (hno : ¬ ∃ γ : ℝ → ℂ, ContDiff ℝ ⊤ γ ∧ Filled32 cM ⊆ Set.range γ)
    (hge : (1 : ENNReal) ≤ dimH (Filled32 cM)) :
    (1 : ENNReal) < dimH (Filled32 cM)
```

`L2At` is the single-`C^∞`-curve hypothesis defined in
`Dimension/GlynnDimension.lean`; it is not the paper's finite-union real-analytic
L2′. `hno` is the no-single-curve input.

## `DimLowerBound.one_le_dimH_filled32_cM`

`Dimension/DimLowerBound.lean`

```lean
theorem one_le_dimH_filled32_cM : (1 : ENNReal) ≤ dimH (Filled32 cM)
```

This depends on the cited connectedness axiom
`ExternalDeps.siqueira_connected`; the general lemma
`one_le_dimH_of_isPreconnected` uses only standard axioms.

## `GlynnDimension.no_curve_subset_cM_of_geometric_inputs`

```lean
theorem no_curve_subset_cM_of_geometric_inputs
    (h : ∃ (p v lam : ℂ) (γ : ℝ → ℂ) (f : ℂ → ℂ) (J : Set ℂ),
      J ⊆ Filled32 cM ∧ IsParametrizedArc γ p ∧ HasDerivAt γ v 0 ∧ v ≠ 0 ∧
      HasDerivAt f lam p ∧ f p = p ∧ lam.im ≠ 0 ∧
      J ⊆ γ '' Set.Icc (-1 : ℝ) 1 ∧ Set.MapsTo f J J ∧
      ∃ z : ℕ → ℂ, (∀ n, z n ∈ J) ∧ (∀ n, z n ≠ p) ∧ Tendsto z atTop (𝓝 p)) :
    ¬ ∃ γ' : ℝ → ℂ, ContDiff ℝ ⊤ γ' ∧ Filled32 cM ⊆ Set.range γ'
```

The geometric package `h` is assumed, not constructed. The paper's
Theorem 4.3 is the unconditional hand proof by rotation symmetry; this Lean
theorem is a reduction, not that proof.


## `ZeroArea.area_eq_zero_of_super_solution`

`Dimension/ZeroArea.lean`

```lean
theorem area_eq_zero_of_super_solution
    (hρ : ρ < 1)
    (hmeas : Measurable h)
    (hint : ∫⁻ x, h x ≠ ⊤)
    (hcover : ∀ n, μ K ≤ ∫⁻ x, S n x)
    (hmono : Monotone L)
    (hhom : ∀ c f, L (fun x => c * f x) = fun x => c * L f x)
    (hrec : ∀ n, S (n + 1) = L (S n))
    (hbase : S 0 ≤ h)
    (hcontract : L h ≤ fun x => ρ * h x) :
    μ K = 0
```

This is the kernel-checked abstract reduction, not the concrete area-zero
theorem. The
specific inputs `hcover`, `hbase`, `hint`, and `hcontract` are not constructed
here. Axioms: `[propext, Classical.choice, Quot.sound]`.


## `AbstractBounds.dimH_le_of_cover_decay`

`Dimension/AbstractBounds.lean`

```lean
theorem dimH_le_of_cover_decay
    (K : Set X) (d : ℝ≥0)
    (t : ∀ n, ι n → Set X) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ᶠ n, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hcover : ∀ᶠ n, K ⊆ ⋃ i, t n i)
    (hsum : Tendsto (fun n => ∑ i, Metric.ediam (t n i) ^ (d : ℝ)) atTop (𝓝 0)) :
    dimH K ≤ (d : ℝ≥0∞)
```

This is the formalized final cover step of the upper-bound strategy. It does
not supply the geometric covers or Koebe constants. Axioms:
`[propext, Classical.choice, Quot.sound]`.

## `AbstractBounds.sum_rpow_le_const_mul_sum_sq`

The finite-sum perturbation inequality behind the \(L_s\) bound. It takes
\(m\le a_i\) and \(s\le2\); it does not prove \(m\le|\psi_k'|\).
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `VoronoiCrescentPQ.crescentAll_eq_crescentTwo`

`Dimension/VoronoiCrescentPQ.lean` (imported by `Fractonia.lean`)

```lean
theorem crescentAll_eq_crescentTwo {q : ℕ} (hq3 : 3 ≤ q) (c : ℂ) (hc : c ≠ 0)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout) :
    crescentAll q c Rin Rout = crescentTwo q c Rin Rout
```

All `q - 1` reflection disks collapse to the two adjacent bites. The proof uses
the strict exclusion `Rout < ‖w - b_j‖` and exact branch positions.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `VoronoiCrescentPQ.crescent_sibling_escape`

```lean
theorem crescent_sibling_escape {_p q : ℕ} (hq3 : 3 ≤ q) {c w : ℂ} (_hc : c ≠ 0)
    {Rin Rout : ℝ} (_hRin0 : 0 ≤ Rin) (_hio : Rin < Rout)
    (hw : w ∈ crescentAll q c Rin Rout) :
    ∀ j, 1 ≤ j → j ≤ q - 1 →
      Rout < ‖c + zetaQ q ^ j * (w - c)‖
```

Every forward sibling of a crescent point lies outside the sibling disk. The
rotation identity is `c + ζ^j (w-c) = ζ^j (w - b_{q-j})`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `VoronoiCrescentPQ.psiBranch_spec`

```lean
theorem psiBranch_spec {p q : ℕ} (hp : 0 < p) (_hq : 0 < q)
    {c γ0 w : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q) (m : ℕ) :
    (psiBranch p q c γ0 m w) ^ p = (w - c) ^ q
```

Each `ψ_m` is a genuine `p`-th root of `(w-c)^q`. The hypothesis `c ≠ 0` is
necessary; at `c = 0`, `γ0 = 0` and the identity fails for `w ≠ 0`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `VoronoiCrescentPQ.psiBranch_inj`

```lean
theorem psiBranch_inj {p q : ℕ} (hp : 0 < p) (hq3 : 3 ≤ q)
    {c γ0 : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ crescentAll q c Rin Rout)
    (hw₂ : w₂ ∈ crescentAll q c Rin Rout)
    {m n : ℕ} (hm : m < p) (hn : n < p)
    (h : psiBranch p q c γ0 m w₁ = psiBranch p q c γ0 n w₂) :
    m = n ∧ w₁ = w₂
```

On the crescent, branch equality forces the same index (in `[0, p)`) and the
same point. The range `m, n < p` is essential: `ψ_{m+p} = ψ_m`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `VoronoiCrescentPQ.psiBranch_disjoint`

```lean
theorem psiBranch_disjoint {p q : ℕ} (hp : 0 < p) (hq3 : 3 ≤ q)
    {c γ0 : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout)
    {m n : ℕ} (hm : m < p) (hn : n < p) (hmn : m ≠ n) :
    Disjoint (psiBranch p q c γ0 m '' crescentAll q c Rin Rout)
      (psiBranch p q c γ0 n '' crescentAll q c Rin Rout)
```

Distinct inverse branches have disjoint images on the crescent, supplying the
cylinder-disjointness input for the multibite GDMS.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `UnitCircleDimension.dimH_unitCircle`

`Dimension/UnitCircleDimension.lean`

```lean
theorem dimH_unitCircle : dimH (Metric.sphere (0 : ℂ) 1) = 1
```

The unit circle is the 2-Lipschitz image of `[-π, π]` (upper bound) and the
real part of its upper semicircle is `[-1, 1]` (lower bound). This is the
geometric half of the `c = 0` calibration; the arithmetic side is
`GlynnDimension.zero_model_simon_formula`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

## `IsDendrite.isPreconnected_inter`

`Companions/Dendrite.lean`

```lean
theorem IsDendrite.isPreconnected_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) :
    IsPreconnected (A ∩ B)
```

The intersection of two preconnected subsets of a dendrite is preconnected.
The proof follows the separation/connected-component argument of Nadler,
*Continuum Theory*, Theorem 10.10, adapted from
`formal-papers/PaperLib/Topology/Connected/Dendrite.lean`.
Axioms: `[propext, Classical.choice, Quot.sound]`.

Companion statements in the same file:

```lean
theorem IsDendrite.isConnected_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsConnected A) (hB : IsConnected B) (hne : (A ∩ B).Nonempty) :
    IsConnected (A ∩ B)

theorem IsDendrite.isContinuum_inter (hX : IsDendrite X) {A B : Set X}
    (hA : IsContinuum A) (hB : IsContinuum B) (hne : (A ∩ B).Nonempty) :
    IsContinuum (A ∩ B)
```

## Transversality core (paper 06)

`Transversality/Core.lean`, `Transversality/Integrality.lean`, and
`Transversality/Main.lean` formalize the algebraic valuation heart of the
paper-06 transversality proof. The headline is

```lean
theorem Transversality.transversality_core
    (v : AddValuation K (WithTop ℤ)) [CharZero K]
    {p q : ℕ} (hpq : q < p) (hp : 0 < p) (hq : 0 < q)
    (hq0 : v (q : K) = 0) (hp0 : 0 < v (p : K))
    {a : K} {z : ℕ → K} {ell n : ℕ}
    (hell : 0 < ell) (hn : 0 < n)
    (hz0 : z 0 = a)
    (hstep : ∀ j, 1 ≤ j → j ≤ ell + n → (z j - a) ^ q = (z (j - 1)) ^ p)
    (hclosure : z (ell + n) = z ell)
    (hznz : ∀ j, j ≤ ell + n → z j ≠ 0)
    (hzna : ∀ j, 1 ≤ j → j ≤ ell + n → z j ≠ a)
    {eta : K} (heta : eta = z (ell + n - 1) / z (ell - 1))
    (heta_pow : eta ^ p = 1) (heta_ne : eta ≠ 1)
    (hprime : v (eta - 1) < v (p : K)) :
    V ((p : K) / (q : K)) a z (ell + n) -
      V ((p : K) / (q : K)) a z ell ≠ 0
```

The hypotheses and proof are the paper's: `integrality` proves `v a ≥ 0` and
`v (z j) ≥ 0`; `small_derivative` proves `v(D_j) ≥ v(p)`; `unit_congruence`
proves `v(V_j - 1) ≥ v(p)`; `factorization` is the seam factorization; and
`transversality_core` combines them to show the transversality derivative is
nonzero.

**Conditional input.** `transversality_core` takes the cyclotomic-prime
inequality `v(eta - 1) < v(p)` at a prime over `p` as the hypothesis `hprime`.
That inequality is formalized for the cyclotomic field in
`Transversality/CyclotomicPrime.lean` and transferred to an arbitrary number
field in `Transversality/CyclotomicPrimeTransfer.lean`, so the corresponding
height-one-prime inequality is available in any number field.
`transversality_core` keeps `hprime` as an explicit `AddValuation` hypothesis;
passing from the height-one prime to that `AddValuation` is the standard
valuation construction. The axiom audit is `axiom-audit-transversality.txt`:
`[propext, Classical.choice, Quot.sound]` for all headline declarations,
no `sorryAx`, no `native_decide`.

## Cyclotomic norm inputs

`Transversality/CyclotomicNorm.lean` formalizes the arithmetic half of the
cyclotomic-prime lemma:

```lean
theorem Transversality.eval_one_cyclotomic_not_prime_pow
    {d : ℕ} (hd : ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ, p ^ k ≠ d) :
    eval 1 (cyclotomic d ℤ) = 1

theorem Transversality.eval_one_cyclotomic_prime_pow
    (p k : ℕ) [Fact (Nat.Prime p)] :
    eval 1 (cyclotomic (p ^ (k + 1)) ℤ) = (p : ℤ)

theorem Transversality.norm_sub_one_eq_eval
    {n : ℕ} [NeZero n] {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ n) [IsCyclotomicExtension {n} K L]
    (h : 2 < n) (hirr : Irreducible (cyclotomic n K)) :
    Algebra.norm K (ζ - 1) = ((eval 1 (cyclotomic n ℤ) : ℤ) : K)

theorem Transversality.norm_sub_one_eq_one_of_not_prime_pow ...
theorem Transversality.norm_sub_one_eq_prime_of_prime_pow ...
theorem Transversality.associated_sub_one_of_primitiveRoots ...
```

The ideal-valuation inequality `v_P(η-1) < v_P(ρ)` is proved in
`Transversality/CyclotomicPrime.lean` (`cyclotomic_prime_valuation`) and
`Transversality/CyclotomicPrimeTransfer.lean`
(`cyclotomic_prime_valuation_numberField`).
Axioms: `[propext, Classical.choice, Quot.sound]` for all six declarations.


## Norm--valuation bridge (ported)

`Transversality/NormValuation.lean` ports the `NumberField` section of
`formal-papers/PaperLib/NumberTheory/NumberField/NormValuation.lean` to the
Fractonia Lean 4.34 pin. It proves `NumberField.idealVal`, the
norm--valuation factorization
`padicValNat_natAbs_norm_eq_sum_inertiaDegNat`, and the unique-prime
specialization `padicValNat_natAbs_norm_eq_of_unique_prime`, all with standard
axioms. `lake build Transversality.NormValuation` succeeds (8803 jobs).

The bridges from `NumberField.primesOverNat` to `Ideal.primesOver` and from
`NumberField.ramificationIdxNat`/`inertiaDegNat` to
`Ideal.ramificationIdxIn`/`inertiaDegIn` are closed in
`Transversality/CyclotomicPrime.lean`.


## Cyclotomic-prime lemma (full case analysis)

`Transversality/CyclotomicPrime.lean` proves the full lemma in the cyclotomic
field. For `p > 2`, `d > 1` with `d ∣ p`, `F = ℚ(ζ_d)`, and a primitive
`d`-th root `η`, some prime `v` of `𝓞 F` over a rational prime dividing `p`
satisfies

```lean
theorem Transversality.cyclotomic_prime_valuation
    (p d : ℕ) [NeZero d] (hp : 2 < p) (hd : 1 < d) (hdp : d ∣ p)
    [IsCyclotomicExtension {d} ℚ F]
    {η : F} (hη : IsPrimitiveRoot η d) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) ∧
        NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 F)
```

The proof splits into three cases:

* **`d` is not a prime power.** `N(η - 1) = 1`; the norm--valuation sum at any
  prime `ρ ∣ p` forces `idealVal v (η - 1) = 0`, while `idealVal v p > 0`.
* **`d = ρ^j` with `d > 2`.** The norm is `ρ`; the unique prime over `ρ` has
  `idealVal (η - 1) = 1 < ρ^{j-1}(ρ - 1) = idealVal ρ`, and
  `idealVal ρ ≤ idealVal p`.  The odd case is
  `cyclotomic_prime_power_valuation`; the `2`-power case is
  `cyclotomic_prime_power_valuation_two`.
* **`d = 2`.** If `4 ∣ p`, the prime over `2` gives
  `idealVal (η - 1) = idealVal 2 < idealVal p`; if `4 ∤ p`, an odd prime factor
  of `p` gives `idealVal (η - 1) = 0 < idealVal p`.

The proof uses `primesOverNat_eq_singleton_of_ncard`,
`idealVal_natCast_eq_ramificationIdxNat`,
`padicValNat_natAbs_norm_eq_of_unique_prime`, the norm lemmas
`norm_toInteger_sub_one_of_prime_ne_two`,
`norm_toInteger_sub_one_of_eq_two_pow`, and
`norm_toInteger_sub_one_eq_one`, and the unit-at-a-prime helper
`idealVal_eq_zero_of_padicValNat_norm_eq_zero`.
`lake build Transversality.CyclotomicPrime` succeeds (8805 jobs); axioms
`[propext, Classical.choice, Quot.sound]` for all headline declarations.

The passage from the cyclotomic field to a general number field containing
`η` is formalized in `Transversality/CyclotomicPrimeTransfer.lean`; see the
next section.


## Transfer to a general number field

`Transversality/CyclotomicPrimeTransfer.lean` proves the transfer and the
general-number-field form of the lemma:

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

The proof builds `L = ℚ⟮η⟯`, applies `cyclotomic_prime_valuation` in `L`,
extends the prime to `𝓞 K` with
`Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain`, and transfers the
valuation with
`Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul`:
`idealVal v (algebraMap x) = e(v/w) * idealVal w x`.  Axioms
`[propext, Classical.choice, Quot.sound]` for all headline declarations;
`lake build Transversality.CyclotomicPrimeTransfer` succeeds (8806 jobs).


## Non-coprime `(2q,q)`, `(ℓ,n)=(2,1)`, `η=-1` (paper 06 extension)

`Transversality/P2QEtaMinusOne.lean` proves the first genuinely non-coprime
family of the transversality problem. At `p=2q` the branches are
`z_j = a + ζ_j z_{j-1}^2`, and the seam case `z_2=-z_1` forces `ζ_3=ζ_2`.
Writing `u=z_1`, `ξ=ζ_2`, `θ=ζ_1`, the orbit equations reduce to

```lean
C(u) : 2 + ξ*u - θ*u*(1 + ξ*u)^2 = 0
```

and the derivative to

```lean
w' = 4*u*ξ*(u*ξ + 1)*(2*θ*u^2*ξ + θ*u - 1).
```

The Bézout identity for the two factors has right-hand side
`θ^2*ξ^2*(θ^2 + 11*θ*ξ - ξ^2)`, the resultant. The final input is

```lean
lemma Transversality.no_root_of_unity_quadratic {q : ℕ} (hq : q ≠ 0) {ρ : ℂ}
    (hρ : ρ ^ q = 1) (hquad : ρ ^ 2 + 11 * ρ - 1 = 0) : False
```

(the conjugate of `hquad` plus `‖ρ‖=1` gives `22ρ=0`). The headline is

```lean
theorem Transversality.p2q_eta_minus_one_derivative_ne_zero
    (q : ℕ) (hq2 : 2 ≤ q)
    (a z1 z2 ζ1 ζ2 ζ3 : ℂ)
    (hζ1 : ζ1 ^ q = 1) (hζ2 : ζ2 ^ q = 1)
    (hz1 : z1 = a + ζ1 * a ^ 2)
    (hz2 : z2 = a + ζ2 * z1 ^ 2)
    (hz3 : a + ζ3 * z2 ^ 2 = z2)
    (hz21 : z2 = -z1) (hz1ne : z1 ≠ 0) :
    (1 + 2 * ζ3 * z2 * (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a)))
      - (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a)) ≠ 0
```

`lake env lean Transversality/P2QEtaMinusOne.lean` succeeds; axioms
`[propext, Classical.choice, Quot.sound]`. The general `(ℓ,n)` case is not
formalized and remains open.

## Base-3 fingerprint (freeness arithmetic)

`Dimension/Freeness.lean` proves the arithmetic core of the freeness lemma for
the three inverse branches. It defines

```lean
def Glynn.fpSum : List ℤ → ℤ
  | [] => 0
  | d :: ds => d * 3 ^ ds.length + 2 * fpSum ds
```

with the append recursion

```lean
lemma Glynn.fpSum_append (l : List ℤ) (d : ℤ) :
    fpSum (l ++ [d]) = d * 2 ^ l.length + 3 * fpSum l
```

and the injectivity theorem

```lean
lemma Glynn.fingerprint_injective : ∀ (l l' : List ℤ),
    (∀ d ∈ l, d = 0 ∨ d = 1 ∨ d = 2) →
    (∀ d ∈ l', d = 0 ∨ d = 1 ∨ d = 2) →
    l.length = l'.length →
    (3 : ℤ) ^ l.length ∣ fpSum l - fpSum l' →
    l = l'
```

The proof reduces the divisibility modulo 3, forces the last digits to agree,
and inducts on the list. Axioms `[propext, Classical.choice, Quot.sound]` for
`fingerprint_injective`; `fpSum_append` uses `[propext]`. The analytic step
from the Puiseux expansion at infinity to `fpSum` is not formalized.
