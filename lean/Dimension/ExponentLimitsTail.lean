import Mathlib
import Asymptotics.WaveLawExt
/-!
# Theorem 2, Step 4 and the constants

This closes the remaining [paper] parts of Theorem 2 in
`wave-law-extensions.md` that are pure real analysis:

* the constants `R₀` and `C` of the theorem, with the `p = 3/2` values
  (`R₀ = 16` for `‖c‖ ≤ 8`, error exponent `9/4`);
* the **exponential tail estimate** `e^{-p aₙ} ≤ e^p e^{-p² a₀}` from
  monotonicity and `a₁ ≥ p a₀ - 1`;
* the **series tail bound** `|Σ p^{-(n+2)} δₙ| ≤ K/(p(p-1))` when `|δₙ| ≤ K`,
  via the geometric sum `Σ_{n≥0} p^{-(n+2)} = 1/(p(p-1))`.

What remains [paper] after this file is only the assembly of Steps 1–4 into
the stated `G(z)` formula (the step-by-step estimates are all here or in
`WaveLawExt.lean`).
-/

namespace ExponentLimitsTail

open Filter

/-! ## Constants -/

/-- Theorem 2's escape radius
`R₀ = max ((2‖c‖)^(1/p), 4^(1/(p-1)))`. -/
noncomputable def R0 (p : ℝ) (c : ℂ) : ℝ :=
  max ((2 * ‖c‖) ^ (1 / p)) (4 ^ (1 / (p - 1)))

/-- Theorem 2's error constant
`C = ‖c‖²/p + 2‖c‖ e^p / (p(p-1))`. -/
noncomputable def Cconst (p : ℝ) (c : ℂ) : ℝ :=
  ‖c‖ ^ 2 / p + 2 * ‖c‖ * Real.exp p / (p * (p - 1))

/-- For `p = 3/2` the error exponent is `min(3, 9/4) = 9/4`. -/
theorem error_exponent_three_halves :
    min (2 * ((3 : ℝ) / 2)) (((3 : ℝ) / 2) ^ 2) = 9 / 4 := by
  rw [min_eq_right]
  · norm_num
  · norm_num

/-- **`R₀ = 16` at `p = 3/2` for `‖c‖ ≤ 8`.** -/
theorem R0_three_halves {c : ℂ} (hc : ‖c‖ ≤ 8) : R0 (3 / 2) c = 16 := by
  unfold R0
  have hR : (4 : ℝ) ^ (1 / ((3 : ℝ) / 2 - 1)) = 16 := by
    have h : 1 / ((3 : ℝ) / 2 - 1) = 2 := by norm_num
    rw [h]
    norm_num
  rw [max_eq_right]
  · exact hR
  · rw [hR]
    have hle : 2 * ‖c‖ ≤ 16 := by linarith [norm_nonneg c]
    have h1 : (2 * ‖c‖) ^ (1 / ((3 : ℝ) / 2)) ≤ (16 : ℝ) ^ (1 / ((3 : ℝ) / 2)) :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)
    have h2 : (16 : ℝ) ^ (1 / ((3 : ℝ) / 2)) ≤ 16 := by
      have h : (1 : ℝ) / ((3 : ℝ) / 2) ≤ 1 := by norm_num
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) h
      simpa using this
    linarith

/-- The error constant is nonnegative for `p > 1`. -/
theorem Cconst_nonneg {p : ℝ} (hp : 1 < p) (c : ℂ) : 0 ≤ Cconst p c := by
  unfold Cconst
  have hp0 : 0 < p := by linarith
  have hden : 0 < p * (p - 1) := mul_pos hp0 (by linarith)
  have h1 : 0 ≤ ‖c‖ ^ 2 / p := div_nonneg (sq_nonneg _) hp0.le
  have h2 : 0 ≤ 2 * ‖c‖ * Real.exp p / (p * (p - 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg c)) (Real.exp_pos p).le) hden.le
  linarith

/-! ## Step 4: the tail estimates -/

/-- **Monotone exponential tail.** If `aₙ ≥ a₁` for `n ≥ 1` and
`a₁ ≥ p a₀ - 1`, then `e^{-p aₙ} ≤ e^p e^{-p² a₀}` for `n ≥ 1`. -/
theorem green_tail_exp_bound {p a0 a1 : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (hmono : ∀ n : ℕ, 1 ≤ n → a1 ≤ a n) (ha1 : p * a0 - 1 ≤ a1) :
    ∀ n : ℕ, 1 ≤ n → Real.exp (-p * a n) ≤ Real.exp p * Real.exp (-(p ^ 2) * a0) := by
  intro n hn
  have h1 : Real.exp (-p * a n) ≤ Real.exp (-p * a1) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hmono n hn]
  have h2 : Real.exp (-p * a1) ≤ Real.exp (-p * (p * a0 - 1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [ha1]
  have h3 : Real.exp (-p * (p * a0 - 1)) = Real.exp p * Real.exp (-(p ^ 2) * a0) := by
    rw [show -p * (p * a0 - 1) = p + (-(p ^ 2) * a0) by ring, Real.exp_add]
  linarith

/-- **The geometric tail weight.** `Σ_{n≥0} p^{-(n+2)} = 1/(p(p-1))` for
`p > 1`. -/
theorem tsum_green_tail_weights {p : ℝ} (hp : 1 < p) :
    ∑' n : ℕ, (1 / p) ^ (n + 2) = 1 / (p * (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ 1 / p := by positivity
  have hr1 : 1 / p < 1 := by
    rw [div_lt_one hp0]
    linarith
  have hgeo : ∑' n : ℕ, (1 / p) ^ n = (1 - 1 / p)⁻¹ :=
    tsum_geometric_of_lt_one hr0 hr1
  have hshift : ∑' n : ℕ, (1 / p) ^ (n + 2) = (1 / p) ^ 2 * ∑' n : ℕ, (1 / p) ^ n := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_add]
    ring
  rw [hshift, hgeo]
  field_simp

/-- **Step 4, the series tail bound.** If `|δₙ| ≤ K`, then the weighted tail
`Σ p^{-(n+2)} δₙ` is bounded by `K/(p(p-1))`. -/
theorem green_tail_tsum_bound {p : ℝ} (hp : 1 < p) {δ : ℕ → ℝ} {K : ℝ}
    (hδ : ∀ n, |δ n| ≤ K) :
    |∑' n : ℕ, (1 / p) ^ (n + 2) * δ n| ≤ K / (p * (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ 1 / p := by positivity
  have hr1 : 1 / p < 1 := by
    rw [div_lt_one hp0]
    linarith
  have hterm : ∀ n : ℕ, |(1 / p) ^ (n + 2) * δ n| ≤ (1 / p) ^ (n + 2) * K := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / p) ^ (n + 2))]
    exact mul_le_mul_of_nonneg_left (hδ n) (by positivity)
  have hgeom : Summable (fun n : ℕ => (1 / p) ^ (n + 2) * K) := by
    have hbase : Summable (fun n : ℕ => (1 / p) ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hshift : Summable (fun n : ℕ => (1 / p) ^ (n + 2)) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ => (1 / p) ^ n) 2).mpr hbase
      simpa [Nat.add_comm] using h
    exact hshift.mul_right K
  have hpos : ∀ n : ℕ, |(1 / p) ^ (n + 2) * δ n| =
      (1 / p) ^ (n + 2) * |δ n| := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / p) ^ (n + 2))]
  have habs : Summable (fun n : ℕ => |(1 / p) ^ (n + 2) * δ n|) :=
    Summable.of_norm_bounded hgeom (fun n => by simpa using hterm n)
  have habs2 : Summable (fun n : ℕ => (1 / p) ^ (n + 2) * |δ n|) :=
    habs.congr (fun n => hpos n)
  calc |∑' n : ℕ, (1 / p) ^ (n + 2) * δ n|
      = ‖∑' n : ℕ, (1 / p) ^ (n + 2) * δ n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖(1 / p) ^ (n + 2) * δ n‖ := norm_tsum_le_tsum_norm habs
    _ = ∑' n : ℕ, (1 / p) ^ (n + 2) * |δ n| := by
        apply tsum_congr
        intro n
        rw [Real.norm_eq_abs, hpos n]
    _ ≤ ∑' n : ℕ, (1 / p) ^ (n + 2) * K := by
        apply Summable.tsum_le_tsum _ habs2 hgeom
        intro n
        exact mul_le_mul_of_nonneg_left (hδ n) (by positivity)
    _ = K * ∑' n : ℕ, (1 / p) ^ (n + 2) := by
        rw [tsum_mul_right]
        ring
    _ = K / (p * (p - 1)) := by
        rw [tsum_green_tail_weights hp]
        ring

#print axioms ExponentLimitsTail.error_exponent_three_halves
#print axioms ExponentLimitsTail.R0_three_halves
#print axioms ExponentLimitsTail.Cconst_nonneg
#print axioms ExponentLimitsTail.green_tail_exp_bound
#print axioms ExponentLimitsTail.tsum_green_tail_weights
#print axioms ExponentLimitsTail.green_tail_tsum_bound

end ExponentLimitsTail
