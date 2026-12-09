import Mathlib
import Dimension.GlynnDimension
import Core.GlynnLog
import Core.GlynnZero
/-!
# The `c = 0` control: `Filled32 0 = closedBall 0 1`

At `c = 0` the correspondence is `w^2 = z^3`, so every branch satisfies
`‖w‖ = ‖z‖^(3/2)`. The filled set is the closed unit disk. The proof reuses
the log-branch computation `GLog 0 = closedBall 0 1` for the inclusion
`disk ⊆ Filled32`, and a norm-growth argument for the reverse inclusion.
-/

namespace GlynnZeroFilled

open Complex GlynnDimension

/-- The one-step correspondence filled set is `Filled32`. -/
theorem K_one_eq_Filled32 : GlynnCorrespondence.K 1 0 = Filled32 0 := rfl

/-- The closed unit disk is in the correspondence filled set. -/
theorem disk_subset_Filled32_zero :
    Metric.closedBall 0 1 ⊆ Filled32 0 := by
  intro z hz
  have h1 : z ∈ GlynnLog.GLog 0 := GlynnZero.disk_subset_GLog_zero hz
  have h2 : z ∈ GlynnCorrespondence.K 1 0 := GlynnLog.GLog_subset_K 0 1 h1
  rwa [K_one_eq_Filled32] at h2

/-- A bounded orbit at `c = 0` cannot start outside the unit disk. -/
theorem Filled32_zero_subset_disk : Filled32 0 ⊆ Metric.closedBall 0 1 := by
  rintro z ⟨u, h0, hb, R, hR⟩
  by_contra hout
  have hz : 1 < ‖z‖ := by
    have : ¬ ‖z‖ ≤ 1 := by
      intro hle
      exact hout (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    linarith [norm_nonneg z]
  have hq : 1 < Real.sqrt ‖z‖ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hz
  have hnorm : ∀ k, ‖u (k + 1)‖ = ‖u k‖ ^ ((3 : ℝ) / 2) := by
    intro k
    have hbk := hb k
    unfold Branch32 at hbk
    have hb' : u (k + 1) ^ 2 = u k ^ 3 := by simpa using hbk
    have h2 : ‖u (k + 1)‖ ^ 2 = ‖u k‖ ^ 3 := by
      rw [← norm_pow, hb', norm_pow]
    have hsq : ‖u (k + 1)‖ = Real.sqrt (‖u k‖ ^ 3) := by
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
    rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hgrowth : ∀ k : ℕ, ‖z‖ * (Real.sqrt ‖z‖) ^ k ≤ ‖u k‖ := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
        have hstep : ‖u (k + 1)‖ = ‖u k‖ ^ ((3 : ℝ) / 2) := hnorm k
        have hbase : ‖z‖ ≤ ‖u k‖ := by
          have hqk : (1 : ℝ) ≤ (Real.sqrt ‖z‖) ^ k := one_le_pow₀ (le_of_lt hq)
          nlinarith
        rw [hstep, GlynnZero.rpow_three_halves _ (norm_nonneg _)]
        have hsqrt_le : Real.sqrt ‖z‖ ≤ Real.sqrt ‖u k‖ := Real.sqrt_le_sqrt hbase
        calc ‖z‖ * (Real.sqrt ‖z‖) ^ (k + 1)
            = (‖z‖ * (Real.sqrt ‖z‖) ^ k) * Real.sqrt ‖z‖ := by ring
          _ ≤ ‖u k‖ * Real.sqrt ‖u k‖ := by
              exact mul_le_mul ih hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / ‖z‖) hq
  have hkpos : R < ‖z‖ * (Real.sqrt ‖z‖) ^ k := by
    have hzpos : 0 < ‖z‖ := by linarith
    rw [div_lt_iff₀ hzpos] at hk
    linarith [hk]
  linarith [hgrowth k, hR k]

/-- The `c = 0` filled set is the closed unit disk. -/
theorem Filled32_zero : Filled32 0 = Metric.closedBall 0 1 :=
  Set.Subset.antisymm Filled32_zero_subset_disk disk_subset_Filled32_zero

/-- The `c = 0` Julia set is the unit circle. -/
theorem frontier_Filled32_zero : frontier (Filled32 0) = Metric.sphere 0 1 := by
  rw [Filled32_zero]
  exact frontier_closedBall 0 (by norm_num)

/-- The interior of the `c = 0` filled set is the open unit disk. -/
theorem interior_Filled32_zero : interior (Filled32 0) = Metric.ball 0 1 := by
  rw [Filled32_zero]
  exact interior_closedBall 0 (by norm_num)

#print axioms GlynnZeroFilled.Filled32_zero
#print axioms GlynnZeroFilled.frontier_Filled32_zero
#print axioms GlynnZeroFilled.interior_Filled32_zero
#print axioms GlynnZeroFilled.disk_subset_Filled32_zero
#print axioms GlynnZeroFilled.Filled32_zero_subset_disk

end GlynnZeroFilled
