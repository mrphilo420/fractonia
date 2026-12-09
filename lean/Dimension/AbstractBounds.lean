import Mathlib
import Cusp.GlynnCusp

/-!
# Formalizable pieces of the dimension bounds

This file isolates two parts of the F3/F4 analysis that do not depend on the
specific 257-word or Arb certificates:

* `sum_rpow_le_const_mul_sum_sq`: the perturbation inequality used to pass
  from the `L_2` contraction to `L_s` for `s ≤ 2`;
* `dimH_le_of_cover_decay`: a finite-cover criterion for an upper bound on
  Hausdorff dimension.

The geometric hypotheses (disk covers, Koebe distortion, cusp partitions,
and the numerical constants) are deliberately not assumed here.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology MeasureTheory

namespace AbstractBounds

/-- Pointwise perturbation inequality. If `m ≤ a` and `s ≤ 2`, then
`a ^ s ≤ (m⁻¹) ^ (2 - s) * a ^ (2 : ℝ)`. This is the algebraic core of the
`L_s` bound; the geometric input is `m ≤ |ψ_k'|`. -/
theorem rpow_le_inv_rpow_mul_sq {a m s : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hs : s ≤ 2) :
    a ^ s ≤ (m⁻¹) ^ (2 - s) * a ^ (2 : ℝ) := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hz : s - 2 ≤ 0 := by linarith
  have hpow : a ^ (s - 2) ≤ m ^ (s - 2) :=
    Real.rpow_le_rpow_of_nonpos hm ha hz
  have hsplit : a ^ s = a ^ (2 : ℝ) * a ^ (s - 2) := by
    calc
      a ^ s = a ^ ((2 : ℝ) + (s - 2)) := by ring_nf
      _ = a ^ (2 : ℝ) * a ^ (s - 2) := Real.rpow_add ha0 (2 : ℝ) (s - 2)
  calc
    a ^ s = a ^ (2 : ℝ) * a ^ (s - 2) := hsplit
    _ ≤ a ^ (2 : ℝ) * m ^ (s - 2) := by gcongr
    _ = (m⁻¹) ^ (2 - s) * a ^ (2 : ℝ) := by
      rw [show m ^ (s - 2) = (m⁻¹) ^ (2 - s) by
        rw [show s - 2 = -(2 - s) by ring, Real.rpow_neg hm.le,
          ← Real.inv_rpow hm.le]]
      exact mul_comm (a ^ (2 : ℝ)) ((m⁻¹) ^ (2 - s))

/-- Finite-sum form of the perturbation inequality. -/
theorem sum_rpow_le_const_mul_sum_sq
    {ι : Type*} [Fintype ι] {a : ι → ℝ} {m s : ℝ}
    (hm : 0 < m) (ha : ∀ i, m ≤ a i) (hs : s ≤ 2) :
    ∑ i, a i ^ s ≤ (m⁻¹) ^ (2 - s) * ∑ i, a i ^ (2 : ℝ) := by
  calc
    ∑ i, a i ^ s ≤ ∑ i, (m⁻¹) ^ (2 - s) * a i ^ (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact rpow_le_inv_rpow_mul_sq hm (ha i) hs
    _ = (m⁻¹) ^ (2 - s) * ∑ i, a i ^ (2 : ℝ) := by
      rw [Finset.mul_sum]

/-- A finite-cover criterion for an upper bound on Hausdorff dimension.
If `K` is covered at every stage by finitely many sets of diameter at most
`r n`, with `r n → 0`, and the sums of `s`-diameters tend to `0`, then
`dimH K ≤ s`. -/
theorem dimH_le_of_cover_decay
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (K : Set X) (d : ℝ≥0)
    (t : ∀ n, ι n → Set X) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hcover : ∀ᶠ n in atTop, K ⊆ ⋃ i, t n i)
    (hsum : Tendsto (fun n => ∑ i, Metric.ediam (t n i) ^ (d : ℝ)) atTop (𝓝 0)) :
    dimH K ≤ (d : ℝ≥0∞) := by
  have hμ : μH[(d : ℝ)] K = 0 := by
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (X := X) (d : ℝ) K r hr t ht hcover
    have hlim : liminf (fun n => ∑ i, Metric.ediam (t n i) ^ (d : ℝ)) atTop = 0 :=
      hsum.liminf_eq
    rw [hlim] at hle
    exact le_antisymm hle (by simp)
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ]; simp)


/-- The filled set at `c_M` is contained in the open disk of radius `4`.
This is the formal counterpart of the escape estimate `|z| ≥ 4 ⇒ z ∉ K`. -/
theorem Filled32_subset_ball_four :
    GlynnDimension.Filled32 GlynnDimension.cM ⊆ Metric.ball (0 : ℂ) 4 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra h
  exact GlynnCusp.not_mem_Filled32_of_four_le (le_of_not_gt h) hz

#print axioms rpow_le_inv_rpow_mul_sq
#print axioms sum_rpow_le_const_mul_sum_sq
#print axioms dimH_le_of_cover_decay
#print axioms Filled32_subset_ball_four

end AbstractBounds
