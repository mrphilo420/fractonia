import Mathlib
import Core.GlynnLog
/-!
# The parameter `c = 0`

At `c = 0` the log branch is `z ↦ z^(3/2)`, and the filled set is the closed
unit disk: the modulus is raised to the power `3/2`, so it decreases inside the
disk and grows geometrically outside.
-/

namespace GlynnZero

/-- The modulus of the log branch at `c = 0` is `‖z‖^(3/2)`. -/
theorem norm_gLog_zero (z : ℂ) :
    ‖GlynnLog.gLog 0 z‖ = ‖z‖ ^ ((3 : ℝ) / 2) := by
  have h : GlynnLog.gLog 0 z = z ^ ((3 : ℂ) / 2) := by
    unfold GlynnLog.gLog
    rw [zero_add]
  rw [h]
  simpa using Complex.norm_cpow_real z ((3 : ℝ) / 2)

/-- `x^(3/2) = x * sqrt x` for `x ≥ 0`. -/
theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]
    simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add h, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- The closed unit disk is contained in `G_0`. -/
theorem disk_subset_GLog_zero :
    Metric.closedBall 0 1 ⊆ GlynnLog.GLog 0 := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  refine ⟨1, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz'
  | succ k ih =>
      rw [Function.iterate_succ_apply', norm_gLog_zero]
      have hmono : ‖(GlynnLog.gLog 0)^[k] z‖ ^ ((3 : ℝ) / 2) ≤
          (1 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) ih (by norm_num)
      simpa using hmono

/-- Nothing outside the disk belongs to `G_0`. -/
theorem GLog_zero_subset_disk : GlynnLog.GLog 0 ⊆ Metric.closedBall 0 1 := by
  rintro z ⟨R, hR⟩
  by_contra hout
  have hz : 1 < ‖z‖ := by
    have : ¬ ‖z‖ ≤ 1 := by
      intro hle
      exact hout (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    linarith [norm_nonneg z]
  have hq : 1 < Real.sqrt ‖z‖ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hz
  have hgrowth : ∀ k : ℕ,
      ‖z‖ * (Real.sqrt ‖z‖) ^ k ≤ ‖(GlynnLog.gLog 0)^[k] z‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep : ‖(GlynnLog.gLog 0)^[k + 1] z‖ =
            ‖(GlynnLog.gLog 0)^[k] z‖ ^ ((3 : ℝ) / 2) := by
          rw [Function.iterate_succ_apply', norm_gLog_zero]
        have hbase : ‖z‖ ≤ ‖(GlynnLog.gLog 0)^[k] z‖ := by
          have hqk : (1 : ℝ) ≤ (Real.sqrt ‖z‖) ^ k := by
            exact one_le_pow₀ (le_of_lt hq)
          nlinarith
        rw [hstep, rpow_three_halves _ (norm_nonneg _)]
        have hsqrt_le : Real.sqrt ‖z‖ ≤ Real.sqrt ‖(GlynnLog.gLog 0)^[k] z‖ :=
          Real.sqrt_le_sqrt hbase
        calc ‖z‖ * (Real.sqrt ‖z‖) ^ (k + 1)
            = (‖z‖ * (Real.sqrt ‖z‖) ^ k) * Real.sqrt ‖z‖ := by ring
          _ ≤ ‖(GlynnLog.gLog 0)^[k] z‖ * Real.sqrt ‖(GlynnLog.gLog 0)^[k] z‖ := by
              exact mul_le_mul ih hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = ‖(GlynnLog.gLog 0)^[k] z‖ * Real.sqrt ‖(GlynnLog.gLog 0)^[k] z‖ := rfl
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / ‖z‖) hq
  have hkpos : R < ‖z‖ * (Real.sqrt ‖z‖) ^ k := by
    have hzpos : 0 < ‖z‖ := by linarith
    rw [div_lt_iff₀ hzpos] at hk
    linarith [hk]
  linarith [hgrowth k, hR k]

/-- `G_0` is the closed unit disk. -/
theorem GLog_zero : GlynnLog.GLog 0 = Metric.closedBall 0 1 :=
  Set.Subset.antisymm GLog_zero_subset_disk disk_subset_GLog_zero

#print axioms GlynnZero.norm_gLog_zero
#print axioms GlynnZero.GLog_zero
#print axioms GlynnZero.rpow_three_halves
#print axioms GlynnZero.disk_subset_GLog_zero
#print axioms GlynnZero.GLog_zero_subset_disk

end GlynnZero
