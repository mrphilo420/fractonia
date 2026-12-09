import Mathlib

/-!
# Rational-exponent fixed point

For integers `p > q > 0`, the equation

`x ^ (p / q) = x + 1 / 5`

has a solution `x > 1`.  This is the existence half of the rational-exponent
trichotomy: at `c = -1/5`, every rational exponent above one has a repelling
fixed point on the positive real axis.

The proof is the intermediate value theorem applied to
`F x = x^p - (x + 1/5)^q` on `[1, X]` with `X = (6/5)^q + 1`.
-/

namespace GlynnRational

/-- For `p > q > 0`, there is `x > 1` with `x^(p/q) = x + 1/5`. -/
theorem exists_fixed_point (p q : ℕ) (hq : 0 < q) (hpq : q < p) :
    ∃ x : ℝ, 1 < x ∧ x ^ ((p : ℝ) / q) = x + 1 / 5 := by
  -- The polynomial difference.
  let F : ℝ → ℝ := fun x => x ^ p - (x + 1 / 5) ^ q
  have hFcont : Continuous F := by
    unfold F
    continuity
  -- F(1) = 1 - (6/5)^q < 0.
  have hF1 : F 1 < 0 := by
    unfold F
    rw [one_pow, show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num]
    have hgt : (1 : ℝ) < (6 / 5 : ℝ) ^ q :=
      one_lt_pow₀ (by norm_num : (1 : ℝ) < 6 / 5) (Nat.ne_of_gt hq)
    linarith
  -- Choose X = (6/5)^q + 1.  Then X > 1 and X^(p-q) > (6/5)^q.
  let X : ℝ := (6 / 5 : ℝ) ^ q + 1
  have hbase_pos : (0 : ℝ) < (6 / 5 : ℝ) ^ q := by positivity
  have hXgt1 : 1 < X := by
    unfold X
    linarith
  have hXpos : 0 < X := lt_trans zero_lt_one hXgt1
  have hXge1 : 1 ≤ X := le_of_lt hXgt1
  have hpq_pos : 0 < p - q := Nat.sub_pos_of_lt hpq
  have hpq_ne : p - q ≠ 0 := Nat.ne_of_gt hpq_pos
  have hXgt_base : (6 / 5 : ℝ) ^ q < X := by
    unfold X
    linarith
  have hX_le_pow : X ≤ X ^ (p - q) := by
    have h : X ^ (1 : ℕ) ≤ X ^ (p - q) :=
      pow_le_pow_right₀ hXge1 (by omega)
    simpa using h
  have hXpow : (6 / 5 : ℝ) ^ q < X ^ (p - q) :=
    lt_of_lt_of_le hXgt_base hX_le_pow
  -- X + 1/5 <= (6/5) X because X >= 1.
  have hXplus_le : X + 1 / 5 ≤ (6 / 5 : ℝ) * X := by
    nlinarith [hXge1]
  have hXplus_nonneg : 0 ≤ X + 1 / 5 := by linarith
  have hpow_le : (X + 1 / 5) ^ q ≤ ((6 / 5 : ℝ) * X) ^ q :=
    pow_le_pow_left₀ hXplus_nonneg hXplus_le q
  rw [mul_pow] at hpow_le
  have hXq_pos : 0 < X ^ q := pow_pos hXpos q
  have hprod_lt : (6 / 5 : ℝ) ^ q * X ^ q < X ^ (p - q) * X ^ q := by
    gcongr
  have hXp_eq : X ^ (p - q) * X ^ q = X ^ p := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hpq)]
  have hFX_gt : 0 < F X := by
    unfold F
    nlinarith [hpow_le, hprod_lt, hXp_eq]
  -- IVT on [1, X].
  have hmem : (0 : ℝ) ∈ Set.Icc (F 1) (F X) :=
    ⟨le_of_lt hF1, le_of_lt hFX_gt⟩
  have hIVT : 0 ∈ F '' Set.Icc (1 : ℝ) X :=
    intermediate_value_Icc (le_of_lt hXgt1) hFcont.continuousOn hmem
  rcases hIVT with ⟨x, hxIcc, hxF⟩
  have hx_ge1 : 1 ≤ x := hxIcc.1
  have hx_ne1 : x ≠ 1 := by
    intro hx1
    rw [hx1] at hxF
    linarith
  have hx_gt1 : 1 < x := lt_of_le_of_ne hx_ge1 (Ne.symm hx_ne1)
  have hx_nonneg : 0 ≤ x := by linarith
  -- From F x = 0, x^p = (x + 1/5)^q.
  have hF_eq : x ^ p = (x + 1 / 5) ^ q := by
    unfold F at hxF
    linarith
  have hxq_nonneg : 0 ≤ x + 1 / 5 := by linarith
  have hpow_div : x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx_nonneg, Real.rpow_natCast]
  have hroot : ((x + 1 / 5) ^ q) ^ ((q : ℝ)⁻¹) = x + 1 / 5 :=
    Real.pow_rpow_inv_natCast hxq_nonneg (Nat.ne_of_gt hq)
  refine ⟨x, hx_gt1, ?_⟩
  calc
    x ^ ((p : ℝ) / q) = (x ^ p) ^ ((q : ℝ)⁻¹) := hpow_div
    _ = ((x + 1 / 5) ^ q) ^ ((q : ℝ)⁻¹) := by rw [hF_eq]
    _ = x + 1 / 5 := hroot

#print axioms GlynnRational.exists_fixed_point

end GlynnRational
