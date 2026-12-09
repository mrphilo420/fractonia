import Mathlib

/-!
# Cylinder-counting criteria for Hausdorff dimension

This module packages the reusable criteria behind the dimension bounds in the
`(3,2)` Glynn programme, in a form that does not depend on the specific
correspondence:

* `dimH_le_of_count_cover` and `dimH_le_of_count_cover_bounded`: if, at every
  stage `n`, a set `K` is covered by `N n` sets of diameter at most `r n`, and
  `N n * (r n) ^ d` tends to `0` (resp. is eventually bounded), then
  `dimH K ≤ d`.  This is the "count the cylinders, divide the logarithms"
  upper bound; the bounded form applies at the critical exponent.
* `dimH_le_of_geometric_cover` and `dimH_le_of_geometric_cover_le`: the
  geometric form, where `N n ≤ C * ρ ^ n`, `r n = θ ^ n`, and
  `ρ * θ ^ d < 1` (resp. `≤ 1`).  This is the form used by a weighted
  graph-directed system with spectral radius `ρ`.
* `le_dimH_of_diam_bound` and `le_dimH_of_ball_bound`: the mass-distribution
  principle in diameter and classical ball forms.  A measure with `μ K > 0`
  and `μ U ≤ C⁻¹ * (ediam U) ^ s` on all small sets forces `s ≤ dimH K`.
* `dimH_iUnion_le_of_forall_le`: a countable union of sets of dimension at
  most `s` has dimension at most `s` (the dimension-gap bookkeeping).

Neither criterion supplies the geometric covers or the measure: those are the
inputs of the specific conformal graph-directed system.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology MeasureTheory

namespace CylinderCounting

/-- Count form of the cover criterion for an upper bound on Hausdorff
dimension.  If `K` is covered at stage `n` by `N n` sets of diameter at most
`r n`, with `r n → 0`, and `N n * (r n) ^ d → 0`, then `dimH K ≤ d`. -/
theorem dimH_le_of_count_cover
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (d : ℝ≥0) (N : ℕ → ℕ) (r : ℕ → ℝ≥0∞)
    (t : ∀ n, Fin (N n) → Set X)
    (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hcover : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i)
    (hsum : Tendsto (fun n => (N n : ℝ≥0∞) * r n ^ (d : ℝ)) atTop (𝓝 0)) :
    dimH K ≤ (d : ℝ≥0∞) := by
  have hμ : μH[(d : ℝ)] K = 0 := by
    have hle :=
      MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (X := X) (d : ℝ) K r hr t ht hcover
    have hbound :
        (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) ≤ᶠ[atTop]
          (fun n => (N n : ℝ≥0∞) * r n ^ (d : ℝ)) := by
      filter_upwards [ht] with n hn
      calc
        ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)
            ≤ ∑ _i : Fin (N n), r n ^ (d : ℝ) :=
              Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hn i) (by positivity)
        _ = (N n : ℝ≥0∞) * r n ^ (d : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlim :
        liminf (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) atTop = 0 := by
      refine le_antisymm ?_ (by simp)
      calc
        liminf (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) atTop
            ≤ liminf (fun n => (N n : ℝ≥0∞) * r n ^ (d : ℝ)) atTop :=
              Filter.liminf_le_liminf hbound
        _ = 0 := hsum.liminf_eq
    rw [hlim] at hle
    exact le_antisymm hle (by simp)
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ]; simp)

/-- Strengthened cover criterion: the cylinder sum only needs to be eventually
bounded, not to tend to zero.  This is the form that applies at the critical
exponent, where `N n * r n ^ d` is constant (e.g. the middle-thirds Cantor set
with `N n = 2 ^ n`, `r n = 3 ^ (-n)`, `d = log 2 / log 3`). -/
theorem dimH_le_of_count_cover_bounded
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (d : ℝ≥0) (N : ℕ → ℕ) (r : ℕ → ℝ≥0∞)
    (t : ∀ n, Fin (N n) → Set X)
    (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hcover : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i)
    (hbound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n in atTop, (N n : ℝ≥0∞) * r n ^ (d : ℝ) ≤ C) :
    dimH K ≤ (d : ℝ≥0∞) := by
  obtain ⟨C, hCtop, hC⟩ := hbound
  have hle :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (X := X) (d : ℝ) K r hr t ht hcover
  have hfg : (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) ≤ᶠ[atTop]
      (fun _ => C) := by
    filter_upwards [ht, hC] with n hn hCn
    calc
      ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)
          ≤ ∑ _i : Fin (N n), r n ^ (d : ℝ) :=
            Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hn i) (by positivity)
      _ = (N n : ℝ≥0∞) * r n ^ (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ C := hCn
  have hsum_le :
      liminf (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) atTop ≤ C := by
    calc
      liminf (fun n => ∑ i : Fin (N n), Metric.ediam (t n i) ^ (d : ℝ)) atTop
          ≤ liminf (fun _ : ℕ => C) atTop := Filter.liminf_le_liminf hfg
      _ = C := by simp
  have hfin : μH[(d : ℝ)] K ≠ ∞ :=
    ne_top_of_le_ne_top hCtop (le_trans hle hsum_le)
  exact dimH_le_of_hausdorffMeasure_ne_top hfin

/-- `(θ ^ n) ^ d = (θ ^ d) ^ n` for `θ ≥ 0`. -/
lemma rpow_nat_mul_rpow {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) (d : ℝ) :
    (θ ^ n) ^ d = (θ ^ d) ^ n := by
  rw [show (θ ^ n : ℝ) = θ ^ (n : ℝ) from (Real.rpow_natCast θ n).symm]
  rw [← Real.rpow_mul hθ (n : ℝ) d, mul_comm (n : ℝ) d]
  rw [Real.rpow_mul hθ d (n : ℝ), Real.rpow_natCast]

/-- Pointwise bound behind the geometric cover criterion. -/
lemma geometric_cover_bound {N : ℕ → ℕ} {C ρ θ : ℝ} {d : ℝ≥0}
    (hN : ∀ n, (N n : ℝ) ≤ C * ρ ^ n) (hθ0 : 0 ≤ θ) (n : ℕ) :
    (N n : ℝ≥0∞) * (ENNReal.ofReal (θ ^ n)) ^ (d : ℝ) ≤
      ENNReal.ofReal (C * (ρ * θ ^ (d : ℝ)) ^ n) := by
  have hNn : (0 : ℝ) ≤ (N n : ℝ) := by positivity
  have hθn : (0 : ℝ) ≤ θ ^ n := pow_nonneg hθ0 n
  have hstep : (N n : ℝ≥0∞) * (ENNReal.ofReal (θ ^ n)) ^ (d : ℝ)
      = ENNReal.ofReal ((N n : ℝ) * (θ ^ n) ^ (d : ℝ)) := by
    calc
      (N n : ℝ≥0∞) * (ENNReal.ofReal (θ ^ n)) ^ (d : ℝ)
          = (N n : ℝ≥0∞) * ENNReal.ofReal ((θ ^ n) ^ (d : ℝ)) :=
              congrArg (fun x => (N n : ℝ≥0∞) * x)
                (ENNReal.ofReal_rpow_of_nonneg hθn d.2)
      _ = ENNReal.ofReal (N n) * ENNReal.ofReal ((θ ^ n) ^ (d : ℝ)) := by
              rw [show (N n : ℝ≥0∞) = ENNReal.ofReal (N n) by simp]
      _ = ENNReal.ofReal ((N n : ℝ) * (θ ^ n) ^ (d : ℝ)) := by
              rw [← ENNReal.ofReal_mul hNn]
  rw [hstep]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrw : (θ ^ n) ^ (d : ℝ) = (θ ^ (d : ℝ)) ^ n :=
    rpow_nat_mul_rpow hθ0 n (d : ℝ)
  calc
    (N n : ℝ) * (θ ^ n) ^ (d : ℝ)
        = (N n : ℝ) * (θ ^ (d : ℝ)) ^ n := by rw [hrw]
    _ ≤ (C * ρ ^ n) * (θ ^ (d : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_right (hN n) (pow_nonneg (Real.rpow_nonneg hθ0 _) n)
    _ = C * (ρ * θ ^ (d : ℝ)) ^ n := by
          rw [mul_pow]
          ring

/-- Geometric specialization of the count criterion.  If the number of
cylinders grows at most like `C * ρ ^ n`, their diameters are at most
`θ ^ n`, and `ρ * θ ^ d < 1`, then `dimH K ≤ d`. -/
theorem dimH_le_of_geometric_cover
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (d : ℝ≥0) (N : ℕ → ℕ)
    {C ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (t : ∀ n, Fin (N n) → Set X)
    (hN : ∀ n, (N n : ℝ) ≤ C * ρ ^ n)
    (hrad : ∀ n, ∀ i, Metric.ediam (t n i) ≤ ENNReal.ofReal (θ ^ n))
    (hcover : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i)
    (hpressure : ρ * θ ^ (d : ℝ) < 1) :
    dimH K ≤ (d : ℝ≥0∞) := by
  have hr : Tendsto (fun n => ENNReal.ofReal (θ ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
  have hq0 : 0 ≤ ρ * θ ^ (d : ℝ) :=
    mul_nonneg hρ (Real.rpow_nonneg hθ0 _)
  have hq : Tendsto (fun n => C * (ρ * θ ^ (d : ℝ)) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hpressure)
  have hlim :
      Tendsto (fun n => ENNReal.ofReal (C * (ρ * θ ^ (d : ℝ)) ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hq
  have hbound : ∀ n,
      (N n : ℝ≥0∞) * (ENNReal.ofReal (θ ^ n)) ^ (d : ℝ) ≤
        ENNReal.ofReal (C * (ρ * θ ^ (d : ℝ)) ^ n) :=
    fun n => geometric_cover_bound hN hθ0 n
  exact dimH_le_of_count_cover K d N (fun n => ENNReal.ofReal (θ ^ n)) t hr
    (Eventually.of_forall hrad) hcover
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => by simp) hbound)

/-- Geometric form at the critical exponent: `ρ * θ ^ d ≤ 1` suffices, at the
cost of a nonnegative multiplicative constant `C`. -/
theorem dimH_le_of_geometric_cover_le
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (d : ℝ≥0) (N : ℕ → ℕ)
    {C ρ θ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (t : ∀ n, Fin (N n) → Set X)
    (hN : ∀ n, (N n : ℝ) ≤ C * ρ ^ n)
    (hrad : ∀ n, ∀ i, Metric.ediam (t n i) ≤ ENNReal.ofReal (θ ^ n))
    (hcover : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i)
    (hpressure : ρ * θ ^ (d : ℝ) ≤ 1) :
    dimH K ≤ (d : ℝ≥0∞) := by
  have hr : Tendsto (fun n => ENNReal.ofReal (θ ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
  have hq0 : 0 ≤ ρ * θ ^ (d : ℝ) :=
    mul_nonneg hρ (Real.rpow_nonneg hθ0 _)
  refine dimH_le_of_count_cover_bounded K d N (fun n => ENNReal.ofReal (θ ^ n)) t hr
    (Eventually.of_forall hrad) hcover ?_
  refine ⟨ENNReal.ofReal C, by simp, ?_⟩
  filter_upwards with n
  calc
    (N n : ℝ≥0∞) * (ENNReal.ofReal (θ ^ n)) ^ (d : ℝ)
        ≤ ENNReal.ofReal (C * (ρ * θ ^ (d : ℝ)) ^ n) :=
          geometric_cover_bound hN hθ0 n
    _ ≤ ENNReal.ofReal C := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            C * (ρ * θ ^ (d : ℝ)) ^ n ≤ C * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hpressure) hC
            _ = C := mul_one C

/-- Mass-distribution principle in diameter form.  If `μ K > 0` and every set
of diameter at most `ε` has `μ`-mass at most `C⁻¹ * (ediam U) ^ s`, then
`dimH K ≥ s`.  (The classical ball form follows by covering a set of diameter
`r` by a ball of radius `r`, so cylinders with `μ`-mass controlled by their
diameters are the intended input.) -/
theorem le_dimH_of_diam_bound
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {s : ℝ≥0} {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    {μ : Measure X} (hμK : μ K ≠ 0)
    (h : ∀ U : Set X, Metric.ediam U ≤ ε →
      μ U ≤ C⁻¹ * (Metric.ediam U) ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH K := by
  have hle : C • μ ≤ μH[(s : ℝ)] := by
    refine Measure.le_hausdorffMeasure (s : ℝ) (C • μ) ε hε ?_
    intro U hU
    calc
      (C • μ) U = C * μ U := by
        rw [MeasureTheory.Measure.smul_apply]
        rfl
      _ ≤ C * (C⁻¹ * (Metric.ediam U) ^ (s : ℝ)) := by
            gcongr
            exact h U hU
      _ = (Metric.ediam U) ^ (s : ℝ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop, one_mul]
  have hCK : C * μ K ≤ μH[(s : ℝ)] K := by
    have h := hle K
    simpa [smul_apply] using h
  have hpos : 0 < C * μ K := ENNReal.mul_pos hC0 hμK
  exact le_dimH_of_hausdorffMeasure_ne_zero (ne_of_gt (lt_of_lt_of_le hpos hCK))

/-- Classical ball form of the mass-distribution principle.  If `μ` is
supported on `K`, `μ K > 0`, and every closed ball centred in `K` of radius
`r ≤ ε` has mass at most `C⁻¹ * r ^ s`, then `dimH K ≥ s`. -/
theorem le_dimH_of_ball_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {s : ℝ≥0} {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    {ε : ℝ} (hε : 0 < ε)
    {μ : Measure X} (hμK : μ K ≠ 0) (hμsupp : μ (Kᶜ) = 0)
    (hball : ∀ x ∈ K, ∀ r : ℝ, 0 ≤ r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ C⁻¹ * (ENNReal.ofReal r) ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH K := by
  refine le_dimH_of_diam_bound (ε := ENNReal.ofReal ε) hC0 hCtop ?_ hμK ?_
  · simpa using ENNReal.ofReal_pos.2 hε
  · intro U hU
    by_cases hUne : U ∩ K = ∅
    · have hUsub : U ⊆ Kᶜ := by
        intro y hy
        simp only [Set.mem_compl_iff]
        intro hyK
        have hmem : y ∈ U ∩ K := Set.mem_inter hy hyK
        rw [hUne] at hmem
        exact hmem
      have hzero : μ U = 0 := by
        have h1 : μ U ≤ 0 := by
          calc μ U ≤ μ Kᶜ := measure_mono hUsub
            _ = 0 := hμsupp
        exact le_antisymm h1 (by simp)
      simp [hzero]
    · rcases Set.nonempty_iff_ne_empty.2 hUne with ⟨x, hxU, hxK⟩
      have hUtop : Metric.ediam U ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ hU
        simp
      set R : ℝ := (Metric.ediam U).toReal with hRdef
      have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
      have hRε : R ≤ ε := by
        have := ENNReal.toReal_mono (by simp : (ENNReal.ofReal ε) ≠ ⊤) hU
        simpa [hRdef, ENNReal.toReal_ofReal hε.le] using this
      have hsub : U ⊆ Metric.closedBall x R := by
        intro y hy
        rw [Metric.mem_closedBall]
        have hed : edist y x ≤ Metric.ediam U := Metric.edist_le_ediam_of_mem hy hxU
        rw [edist_dist] at hed
        exact (ENNReal.ofReal_le_iff_le_toReal hUtop).1 hed
      calc
        μ U ≤ μ (Metric.closedBall x R) := measure_mono hsub
        _ ≤ C⁻¹ * (ENNReal.ofReal R) ^ (s : ℝ) := hball x hxK R hR0 hRε
        _ = C⁻¹ * (Metric.ediam U) ^ (s : ℝ) := by
              rw [show ENNReal.ofReal R = Metric.ediam U from ENNReal.ofReal_toReal hUtop]


/-- A countable union of sets of Hausdorff dimension at most `s` has Hausdorff
dimension at most `s`. -/
theorem dimH_iUnion_le_of_forall_le
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Sort*} [Countable ι] (K : ι → Set X) {s : ℝ≥0∞}
    (h : ∀ i, dimH (K i) ≤ s) :
    dimH (⋃ i, K i) ≤ s := by
  rw [dimH_iUnion]
  exact iSup_le h

#print axioms rpow_nat_mul_rpow
#print axioms geometric_cover_bound
#print axioms dimH_le_of_count_cover
#print axioms dimH_le_of_count_cover_bounded
#print axioms dimH_le_of_geometric_cover
#print axioms dimH_le_of_geometric_cover_le
#print axioms le_dimH_of_diam_bound
#print axioms le_dimH_of_ball_bound
#print axioms dimH_iUnion_le_of_forall_le

end CylinderCounting
