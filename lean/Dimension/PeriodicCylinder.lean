import Cusp.GlynnMisiurewicz

/-!
# Periodic-cylinder constants at `cbar`

This module checks the finite algebraic core of the periodic cylinder lemma:

* `‖cbar - c‖ = 3√3`;
* `(3√3)/2 < 3`, which is the comparison used for the logarithm;
* the critical-tail exponent

  `(3/2) * log 3 / log ((3√3)/2) > 1.46`,

  proved without numerical logarithm approximations.

The analytic measure-theoretic statement (the Bernoulli measure of a cylinder
is `3⁻ⁿ`, Koebe distortion, and the local dimension) is **not** formalised
here; Mathlib does not currently contain the required self-conformal measure
theory.
-/

noncomputable section

namespace Glynn

open Complex

/-- The distance from `cbar` to `c` is `3√3`. -/
lemma norm_cbar_sub_c : ‖cbar - c‖ = 3 * Real.sqrt 3 := by
  rw [cbar_sub_c, norm_mul, Complex.norm_I, mul_one]
  rw [Complex.norm_of_nonneg]
  · rfl
  · unfold s
    positivity

/-- `(3√3)/2 < 3`, the comparison needed for `log ((3√3)/2) < log 3`. -/
lemma three_sqrt_three_half_lt_three : (3 * Real.sqrt 3) / 2 < 3 := by
  have h : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- `1 < (3√3)/2`, so the logarithm in the denominator is positive. -/
lemma one_lt_three_sqrt_three_half : 1 < (3 * Real.sqrt 3) / 2 := by
  have h : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The critical-tail exponent is greater than `1.46`.  This is the inequality
used at the end of the periodic-cylinder argument. -/
theorem critical_exponent_gt_1_46 :
    (3 / 2 : ℝ) * Real.log 3 / Real.log ((3 * Real.sqrt 3) / 2) > 1.46 := by
  have hpos : 0 < Real.log ((3 * Real.sqrt 3) / 2) :=
    Real.log_pos one_lt_three_sqrt_three_half
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : Real.log ((3 * Real.sqrt 3) / 2) < Real.log 3 :=
    Real.log_lt_log (by positivity) three_sqrt_three_half_lt_three
  have h1 : 1.46 * Real.log ((3 * Real.sqrt 3) / 2) <
      1.46 * Real.log 3 :=
    mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 1.46)
  have h2 : 1.46 * Real.log 3 < 1.5 * Real.log 3 :=
    mul_lt_mul_of_pos_right (by norm_num : (1.46 : ℝ) < 1.5) hlog3
  rw [gt_iff_lt, lt_div_iff₀ hpos]
  linarith

/-- The same exponent, written as `d₀`. -/
noncomputable def criticalTailExponent : ℝ :=
  (3 / 2 : ℝ) * Real.log 3 / Real.log ((3 * Real.sqrt 3) / 2)

theorem criticalTailExponent_gt_1_46 : criticalTailExponent > 1.46 :=
  critical_exponent_gt_1_46

#print axioms norm_cbar_sub_c
#print axioms three_sqrt_three_half_lt_three
#print axioms one_lt_three_sqrt_three_half
#print axioms critical_exponent_gt_1_46
#print axioms criticalTailExponent_gt_1_46

end Glynn
