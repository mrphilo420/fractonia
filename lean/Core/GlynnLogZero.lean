import Mathlib
import Core.GlynnLog
import Dimension.GlynnDimension
/-!
# `0` is not in the log-branch filled set at `c_M`

The log branch `gLog c z = c + z^(3/2)` has the exact orbit

   0 ↦ c_M ↦ 3/2 − (9√3/2)i,   ‖3/2 − (9√3/2)i‖ = √63 > 4,

and beyond radius `4` it expands by at least `1` per step. Hence the orbit of
`0` is unbounded and `0 ∉ GLog c_M`; by forward invariance, no inverse iterate
of `0` lies in `GLog c_M`. The fixed point `c̄_M` and the non-real multiplier
are also recorded here.
-/

namespace GlynnLogZero

open Complex GlynnLog GlynnDimension

/-! ## Principal-branch values -/

lemma exp_pi_div_three_I :
    Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

lemma exp_neg_pi_div_three_I :
    Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I) =
      (1 / 2 : ℂ) - (Real.sqrt 3 / 2) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma exp_pi_div_two_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

lemma exp_neg_pi_div_two_I : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
  rw [show (((-(Real.pi / 2) : ℝ) : ℂ) * I) =
      -(((Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.exp_neg, exp_pi_div_two_I, Complex.inv_I]

lemma cM_eq : cM = 3 * Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I) := by
  rw [exp_neg_pi_div_three_I]
  simp [GlynnDimension.cM]
  ring

lemma cMfixed_eq : cMfixed = 3 * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I) := by
  rw [exp_pi_div_three_I]
  simp [GlynnDimension.cMfixed]
  ring

/-- `‖3 exp (x I)‖ = 3`: the exponential factor is a unit complex number. -/
private lemma norm_three_mul_exp (x : ℝ) : ‖(3 : ℂ) * Complex.exp (x * I)‖ = 3 := by
  rw [norm_mul, Complex.norm_exp]
  simp

lemma norm_cM : ‖cM‖ = 3 := by
  rw [cM_eq, norm_three_mul_exp]

lemma norm_cMfixed : ‖cMfixed‖ = 3 := by
  rw [cMfixed_eq, norm_three_mul_exp]

lemma cM_ne_zero : cM ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cM]
  norm_num

lemma cMfixed_ne_zero : cMfixed ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cMfixed]
  norm_num

lemma exp_three_halves_log_three :
    Real.exp ((3 / 2 : ℝ) * Real.log 3) = 3 * Real.sqrt 3 := by
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [show (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]]

/-- The principal logarithm of `3 * exp (x I)` on the principal strip. -/
private lemma log_three_mul_exp {x : ℝ} (hx : -Real.pi < x) (hx' : x ≤ Real.pi) :
    Complex.log (3 * Complex.exp (x * I)) = (Real.log 3 : ℂ) + x * I := by
  have h1 : -Real.pi < (((Real.log 3 : ℂ) + x * I)).im := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im]
    simpa using hx
  have h2 : (((Real.log 3 : ℂ) + x * I)).im ≤ Real.pi := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im]
    simpa using hx'
  rw [← Complex.log_exp h1 h2]
  congr 1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

/-- The principal `3/2` power of `3 * exp (x I)` on the principal strip. -/
private lemma cpow_three_halves_mul_exp {x : ℝ} (hx : -Real.pi < x)
    (hx' : x ≤ Real.pi) :
    (3 * Complex.exp (x * I)) ^ ((3 : ℂ) / 2) =
      (3 * Real.sqrt 3) * Complex.exp (((3 / 2 : ℝ) * x) * I) := by
  have hne : (3 * Complex.exp (x * I) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, log_three_mul_exp hx hx']
  have h : ((Real.log 3 : ℂ) + x * I) * ((3 : ℂ) / 2) =
      ((3 / 2 * Real.log 3 : ℝ) : ℂ) + (((3 / 2 : ℝ) * x) * I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, exp_three_halves_log_three]
  push_cast
  ring

lemma log_cM : Complex.log cM = (Real.log 3 : ℂ) + (-(Real.pi / 3)) * I := by
  rw [cM_eq, log_three_mul_exp (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  push_cast
  ring

lemma log_cMfixed : Complex.log cMfixed =
    (Real.log 3 : ℂ) + ((Real.pi / 3)) * I := by
  rw [cMfixed_eq, log_three_mul_exp (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  push_cast
  ring

lemma cM_cpow_three_halves : cM ^ ((3 : ℂ) / 2) = -(3 * Real.sqrt 3) * I := by
  rw [cM_eq, cpow_three_halves_mul_exp (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  rw [show ((3 / 2 : ℝ) : ℂ) * (((-(Real.pi / 3)) : ℝ) : ℂ) * I =
      (((-(Real.pi / 2)) : ℝ) : ℂ) * I by push_cast; ring, exp_neg_pi_div_two_I]
  ring

lemma cMfixed_cpow_three_halves :
    cMfixed ^ ((3 : ℂ) / 2) = (3 * Real.sqrt 3) * I := by
  rw [cMfixed_eq, cpow_three_halves_mul_exp (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  rw [show ((3 / 2 : ℝ) : ℂ) * (((Real.pi / 3) : ℝ) : ℂ) * I =
      (((Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring, exp_pi_div_two_I]

lemma cMfixed_fixed : gLog cM cMfixed = cMfixed := by
  unfold GlynnLog.gLog
  rw [cMfixed_cpow_three_halves]
  simp [GlynnDimension.cM, GlynnDimension.cMfixed]
  ring

/-! ## The orbit of `0` and the escape step -/

lemma gLog_cM_zero : gLog cM 0 = cM := by
  simp [GlynnLog.gLog]

lemma gLog_cM_cM :
    gLog cM cM = (3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  unfold GlynnLog.gLog
  rw [cM_cpow_three_halves]
  simp [GlynnDimension.cM]
  ring

lemma norm_second :
    ‖(3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I‖ = Real.sqrt 63 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h : ((3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I).re ^ 2 +
      ((3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I).im ^ 2 = 63 := by
    simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [h]

lemma norm_gLog_sub (c z : ℂ) : ‖gLog c z - c‖ ^ 2 = ‖z‖ ^ 3 := by
  have h := GlynnLog.log_branch_spec c z
  calc ‖gLog c z - c‖ ^ 2 = ‖(gLog c z - c) ^ 2‖ := by rw [norm_pow]
  _ = ‖z ^ 3‖ := by rw [h]
  _ = ‖z‖ ^ 3 := by rw [norm_pow]

lemma escape_step {z : ℂ} (hz : 4 ≤ ‖z‖) : ‖z‖ + 1 ≤ ‖gLog cM z‖ := by
  have hsub : ‖gLog cM z - cM‖ = Real.sqrt (‖z‖ ^ 3) := by
    rw [← norm_gLog_sub cM z, Real.sqrt_sq (norm_nonneg _)]
  have hmain : Real.sqrt (‖z‖ ^ 3) - 3 ≤ ‖gLog cM z‖ := by
    linarith [norm_sub_le (gLog cM z) cM, norm_cM]
  have hsqrt : 2 * ‖z‖ ≤ Real.sqrt (‖z‖ ^ 3) := by
    rw [show ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have h2 : (2 : ℝ) ≤ Real.sqrt ‖z‖ := by
      have h := Real.sqrt_le_sqrt hz
      norm_num at h
      exact h
    nlinarith [norm_nonneg z]
  linarith

lemma orbit_lower (k : ℕ) :
    Real.sqrt 63 + (k : ℝ) ≤ ‖(gLog cM)^[k + 2] 0‖ := by
  induction k with
  | zero =>
      have h : ‖(gLog cM)^[2] 0‖ = Real.sqrt 63 := by
        simpa [Function.iterate_succ_apply', gLog_cM_zero, gLog_cM_cM] using norm_second
      simpa using h.ge
  | succ k ih =>
      have h4 : 4 ≤ ‖(gLog cM)^[k + 2] 0‖ := by
        have h63 : (4 : ℝ) ≤ Real.sqrt 63 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 63 by norm_num),
            Real.sqrt_nonneg 63]
        linarith
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply']
      push_cast
      linarith [escape_step h4]

theorem zero_not_mem_GLog : (0 : ℂ) ∉ GlynnLog.GLog GlynnDimension.cM := by
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (R - Real.sqrt 63)
  have hlt : R < ‖(gLog cM)^[k + 2] 0‖ := by
    have : (k : ℝ) > R - Real.sqrt 63 := hk
    linarith [orbit_lower k]
  exact not_le_of_gt hlt (hR (k + 2))

#print axioms GlynnLogZero.zero_not_mem_GLog
#print axioms GlynnLogZero.orbit_lower
#print axioms GlynnLogZero.escape_step
#print axioms GlynnLogZero.norm_gLog_sub
#print axioms GlynnLogZero.cMfixed_fixed
#print axioms GlynnLogZero.cMfixed_cpow_three_halves
#print axioms GlynnLogZero.gLog_cM_zero
#print axioms GlynnLogZero.gLog_cM_cM
#print axioms GlynnLogZero.norm_cM
#print axioms GlynnLogZero.norm_second
#print axioms GlynnLogZero.cM_cpow_three_halves
#print axioms GlynnLogZero.log_cM
#print axioms GlynnLogZero.cM_ne_zero
#print axioms GlynnLogZero.cM_eq

end GlynnLogZero
