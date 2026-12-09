import Mathlib

/-!
# Theorem 2's analytic bound, and the Chabauty finite-set content of T3

Two remaining [paper]/⚠️ items from `exponent-limits.md` and
`wave-law-extensions.md`:

* **Theorem 2, Step 3.**  The first-order Green correction uses
  `Log(1 + u) = u + O(‖u‖²)`.  Mathlib's `Complex.norm_log_one_add_sub_self_le`
  gives `‖Log(1+u) - u‖ ≤ ‖u‖²/(2(1-‖u‖))`; taking real parts yields the bound
  on the `ρ_0` in the theorem.  On `‖u‖ ≤ 1/2` it simplifies to `‖u‖²`.
* **T3, Chabauty.**  "`qℤ → {0}`" for the discrete group `ℤ` means: every
  finite set of nonzero integers is eventually missed by `qℤ`.  That is a
  clean `∀ᶠ` statement, proved below.  The covering-space limit itself still
  needs a topology Mathlib lacks.

The tail bound of Theorem 2 (Step 4) would need the recurrence
`a_{n+1} = p a_n + δ_n` and the geometric estimate on `e^{-p a_n}`; the
summability core is already in `WaveLawExt.summable_green_series`.
-/

namespace ExponentLimitsGreen

open Filter

/-- **Theorem 2, Step 3.**  The real part of the logarithm obeys
`|Re Log(1+u) - Re u| ≤ ‖u‖²/(2(1-‖u‖))` for `‖u‖ < 1`. -/
theorem abs_log_one_add_re_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    |(Complex.log (1 + u)).re - u.re| ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := by
  have h := Complex.norm_log_one_add_sub_self_le hu
  have hre : (Complex.log (1 + u) - u).re = (Complex.log (1 + u)).re - u.re :=
    Complex.sub_re _ _
  calc |(Complex.log (1 + u)).re - u.re|
      = |(Complex.log (1 + u) - u).re| := by rw [hre]
    _ ≤ ‖Complex.log (1 + u) - u‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h

/-- On `‖u‖ ≤ 1/2`, the correction is at most `‖u‖²`: this is the `ρ_0` bound
used in Theorem 2. -/
theorem abs_log_one_add_re_sub_le_of_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    |(Complex.log (1 + u)).re - u.re| ≤ ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
  have h := abs_log_one_add_re_sub_le hu1
  have hpos : 0 < 1 - ‖u‖ := by linarith [norm_nonneg u]
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [norm_nonneg u]
  calc |(Complex.log (1 + u)).re - u.re|
      ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h
    _ ≤ ‖u‖ ^ 2 * 2 / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = ‖u‖ ^ 2 := by ring

/-- **T3, Chabauty finite-set content.**  For every `N`, eventually `qℤ`
misses every nonzero integer of modulus at most `N`.  This is precisely the
finite-set condition for `qℤ → {0}` in the Chabauty topology on subgroups of
the discrete group `ℤ`. -/
theorem chabauty_qZ_finite (N : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ k : ℤ, 0 < k.natAbs → k.natAbs ≤ N → ¬ (q : ℤ) ∣ k := by
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with q hq k hk0 hkN hdiv
  have hdvd : q ∣ k.natAbs := by
    have := (Int.natAbs_dvd_natAbs (a := (q : ℤ)) (b := k)).mpr hdiv
    simpa using this
  have hle : q ≤ k.natAbs := Nat.le_of_dvd hk0 hdvd
  omega

#print axioms ExponentLimitsGreen.abs_log_one_add_re_sub_le
#print axioms ExponentLimitsGreen.abs_log_one_add_re_sub_le_of_half
#print axioms ExponentLimitsGreen.chabauty_qZ_finite

end ExponentLimitsGreen
