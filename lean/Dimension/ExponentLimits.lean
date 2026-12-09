import Mathlib
import Asymptotics.WaveLaw
/-!
# Exponent limits: what survives, and what breaks

We formalise the statements that Mathlib can express; the Riemann-surface
statements are recorded as comments with the precise obstruction.

* **T4 (wave limits)** is formalised in full: four `Tendsto` theorems for the
  envelope `ρ ^ p` as `p → ±∞`, and non-convergence of the wave on `r = R`.
* **T5 (ω-symmetry)** is formalised algebraically: `(ωz)^m = z^m` iff `3 ∣ m`
  for `z ≠ 0`, hence the `(5,2)` member breaks the Glynn symmetry, and the
  principal-root branch inherits exactly this dichotomy.  The log-branch
  anticommutation `(ωz)^(3/2) = -z^(3/2)`, and `arg ω = 2π/3` which it needs,
  are proved in `ExponentLimitsLog.lean`.
* **T1** is formalised only as its algebraic core (Bézout / exponent lattice).
  The full statement is about the *branched cover* `t ↦ t^q`, which needs
  function fields / Riemann–Hurwitz; Mathlib has no Riemann-surface theory.
* **T2** (inversion isomorphism of surfaces) is not formalisable for the same
  reason.
* **T3** (`qℤ → {0}` in Chabauty topology) is formalised only as its
  combinatorial core: a positive multiple of `q` exceeds any `N < q`.
  Mathlib has no Chabauty topology on subgroups of `ℤ` and no covering-space
  convergence.

Nothing in this file uses `sorry`, `admit`, or a nonstandard axiom.
-/

open Filter Topology

namespace ExponentLimits

-- ===========================================================================
-- Theorem 4: the wave breaks at ±∞
-- ===========================================================================

/-- If `0 ≤ ρ < 1`, the envelope `ρ ^ p → 0` as `p → +∞`.  This is the
    `r < R` half of the wave, which flattens out. -/
theorem envelope_tendsto_zero_of_lt_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun p : ℝ => ρ ^ p) atTop (𝓝 (0 : ℝ)) :=
  tendsto_rpow_atTop_of_base_lt_one ρ (by linarith) hρ₁

/-- Scaling by `H` preserves the flat limit. -/
theorem wave_tendsto_zero_of_lt_one {ρ H : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun p : ℝ => H * ρ ^ p) atTop (𝓝 (0 : ℝ)) := by
  simpa using (envelope_tendsto_zero_of_lt_one hρ₀ hρ₁).const_mul H

/-- If `ρ > 1`, the envelope diverges to `+∞` as `p → +∞` (evaluated at a
    crest, where `cos (p θ) = 1`). -/
theorem envelope_tendsto_atTop_of_gt_one {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun p : ℝ => ρ ^ p) atTop atTop :=
  tendsto_rpow_atTop_of_base_gt_one ρ hρ

/-- With `H > 0` the wave itself diverges. -/
theorem wave_tendsto_atTop_of_gt_one {ρ H : ℝ} (hρ : 1 < ρ) (hH : 0 < H) :
    Tendsto (fun p : ℝ => H * ρ ^ p) atTop atTop :=
  (envelope_tendsto_atTop_of_gt_one hρ).const_mul_atTop hH

/-- The mirror statement at `p → -∞`: for `ρ > 1` the envelope flattens. -/
theorem envelope_tendsto_zero_atBot_of_gt_one {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun p : ℝ => ρ ^ p) atBot (𝓝 (0 : ℝ)) :=
  tendsto_rpow_atBot_of_base_gt_one ρ hρ

/-- For `0 < ρ < 1`, as `p → -∞` the envelope diverges (the blow-up side
    swaps). -/
theorem envelope_tendsto_atBot_of_lt_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun p : ℝ => ρ ^ p) atBot atTop :=
  tendsto_rpow_atBot_of_base_lt_one ρ hρ₀ hρ₁

/-- On the circle `r = R` (i.e. `ρ = 1`), `cos (nπ) = (-1)^n` has no limit.
    This is the `θ = π` slice; it alone refutes pointwise convergence of the
    wave on the crest circle. -/
theorem cos_nat_mul_pi_not_tendsto :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => Real.cos (n * Real.pi)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  rcases (Metric.tendsto_atTop.mp hL) (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
  let k : ℕ := N + 1
  let n : ℕ := 2 * k
  have hn_ge : N ≤ n := by dsimp [n, k]; omega
  have hn1_ge : N ≤ n + 1 := by omega
  have hd_n := hN n hn_ge
  have hd_n1 := hN (n + 1) hn1_ge
  have hcos_n : Real.cos (n * Real.pi) = 1 := by
    rw [Real.cos_nat_mul_pi]
    dsimp [n]
    rw [pow_mul]
    norm_num
  have hcos_n1 : Real.cos ((n + 1) * Real.pi) = -1 := by
    have harg : ((n : ℝ) + 1) * Real.pi = (n : ℝ) * Real.pi + Real.pi := by ring
    rw [harg, Real.cos_add, hcos_n]
    norm_num
  have h1 : |(1 : ℝ) - L| < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, hcos_n] using hd_n
  have h2 : |(-1 : ℝ) - L| < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, hcos_n1] using hd_n1
  rw [abs_lt] at h1 h2
  linarith

/-- The wave on the circle does not converge, for any nonzero amplitude `H`. -/
theorem wave_circle_no_limit (H : ℝ) (hH : H ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => H * Real.cos (n * Real.pi)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiv : Tendsto (fun n : ℕ => Real.cos (n * Real.pi)) atTop (𝓝 (L / H)) := by
    have h := hL.div_const H
    simpa [hH] using h
  exact cos_nat_mul_pi_not_tendsto ⟨L / H, hdiv⟩

-- ===========================================================================
-- Theorem 5: the ω-symmetry is a finite-exponent accident
-- ===========================================================================

/-- `ω ≠ 1` because its imaginary part is nonzero. -/
lemma omega_ne_one : GlynnDimension.omega ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [GlynnDimension.omega_im_ne_zero] at him

/-- `ω² ≠ 1`.  From `ω² + ω + 1 = 0`, if `ω² = 1` then `ω.im = 0`. -/
lemma omega_sq_ne_one : GlynnDimension.omega ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  have hsq := congrArg Complex.im GlynnDimension.omega_sq_add
  simp [him, GlynnDimension.omega_im_ne_zero] at hsq

/-- Since `ω³ = 1`, the power depends only on `m % 3`. -/
lemma omega_pow_mod_three (m : ℕ) : GlynnDimension.omega ^ m = GlynnDimension.omega ^ (m % 3) := by
  conv_lhs => rw [show m = 3 * (m / 3) + m % 3 by omega]
  rw [pow_add, pow_mul, GlynnDimension.omega_cube, one_pow, one_mul]

/-- The rotated `m`-th power: `(ωz)^m = ω^(m%3) · z^m`. -/
lemma omega_rotate_pow (m : ℕ) (z : ℂ) :
    (GlynnDimension.omega * z) ^ m = GlynnDimension.omega ^ (m % 3) * z ^ m := by
  rw [mul_pow, omega_pow_mod_three]

/-- **Rotational symmetry dichotomy.**  For `z ≠ 0`, the `m`-th power is
    invariant under `z ↦ ωz` exactly when `3 ∣ m`.  In particular the Glynn
    symmetry (`m = 3`) is destroyed by one increment (`m = 5`). -/
theorem omega_symm_iff_three_dvd (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (GlynnDimension.omega * z) ^ m = z ^ m ↔ 3 ∣ m := by
  constructor
  · intro h
    have hzpow : z ^ m ≠ 0 := pow_ne_zero m hz
    have h' : GlynnDimension.omega ^ (m % 3) * z ^ m = 1 * z ^ m := by
      simpa [omega_rotate_pow] using h
    have homega : GlynnDimension.omega ^ (m % 3) = 1 := mul_right_cancel₀ hzpow h'
    have hmod : m % 3 = 0 := by
      have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases hmcase : m % 3
      · rfl
      · exfalso
        exact omega_ne_one (by simpa [hmcase] using homega)
      · exfalso
        exact omega_sq_ne_one (by simpa [hmcase] using homega)
    exact Nat.dvd_iff_mod_eq_zero.mpr hmod
  · intro h
    have hmod : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [omega_rotate_pow, hmod, pow_zero, one_mul]

/-- Explicit breaking at `(5,2)`: the increment `3 ↦ 5` loses the symmetry. -/
theorem omega_symm_breaks_at_five (z : ℂ) (hz : z ≠ 0) :
    (GlynnDimension.omega * z) ^ 5 ≠ z ^ 5 := by
  intro h
  have hzpow : z ^ 5 ≠ 0 := pow_ne_zero 5 hz
  have h' : GlynnDimension.omega ^ 2 * z ^ 5 = 1 * z ^ 5 := by
    simpa [omega_rotate_pow] using h
  exact omega_sq_ne_one (mul_right_cancel₀ hzpow h')

/-- The principal-root branch `z ↦ sqrt(z^m)` inherits the same dichotomy,
    because `sqrt` is injective (squaring is a left inverse). -/
theorem rootBranch_symm_iff_three_dvd (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    Complex.sqrt ((GlynnDimension.omega * z) ^ m) = Complex.sqrt (z ^ m) ↔ 3 ∣ m := by
  constructor
  · intro h
    have hs := congrArg (fun w : ℂ => w ^ 2) h
    simp [GlynnDimension.sqrt_sq] at hs
    exact (omega_symm_iff_three_dvd m z hz).mp hs
  · intro h
    have heq := (omega_symm_iff_three_dvd m z hz).mpr h
    rw [heq]

-- ===========================================================================
-- Algebraic core of T1: Bézout / the exponent lattice
-- ===========================================================================

/-- For coprime `m, q` the exponents generate all of `ℤ`.  This is the
    function-field step `ℂ(t^q, t^m) = ℂ(t)` behind "the cover depends only
    on `q`".  The topological conclusion itself needs Riemann–Hurwitz and is
    not formalised here. -/
theorem exponent_lattice_is_top {m q : ℕ} (hcop : Nat.Coprime m q) :
    ∃ a b : ℤ, a * (m : ℤ) + b * (q : ℤ) = 1 := by
  refine ⟨Nat.gcdA m q, Nat.gcdB m q, ?_⟩
  calc
    Nat.gcdA m q * (m : ℤ) + Nat.gcdB m q * (q : ℤ)
        = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q := by ring
    _ = (Nat.gcd m q : ℤ) := (Nat.gcd_eq_gcd_ab m q).symm
    _ = 1 := by rw [hcop]; norm_num

-- ===========================================================================
-- Combinatorial core of T3: qℤ eventually leaves a bounded set
-- ===========================================================================

/-- If `N < q`, any positive multiple of `q` is larger than `N`.  This is the
    finite-set condition behind `qℤ → {0}` in the Chabauty topology; the
    covering-space convergence itself is not formalised. -/
theorem multiple_exceeds_bound {N q k : ℕ} (hNq : N < q) (hk : 0 < k) (hdiv : q ∣ k) :
    N < k :=
  lt_of_lt_of_le hNq (Nat.le_of_dvd hk hdiv)

-- ===========================================================================
-- Axiom audit
-- ===========================================================================

#print axioms ExponentLimits.envelope_tendsto_zero_of_lt_one
#print axioms ExponentLimits.wave_tendsto_zero_of_lt_one
#print axioms ExponentLimits.envelope_tendsto_atTop_of_gt_one
#print axioms ExponentLimits.wave_tendsto_atTop_of_gt_one
#print axioms ExponentLimits.envelope_tendsto_zero_atBot_of_gt_one
#print axioms ExponentLimits.envelope_tendsto_atBot_of_lt_one
#print axioms ExponentLimits.cos_nat_mul_pi_not_tendsto
#print axioms ExponentLimits.wave_circle_no_limit
#print axioms ExponentLimits.omega_ne_one
#print axioms ExponentLimits.omega_sq_ne_one
#print axioms ExponentLimits.omega_pow_mod_three
#print axioms ExponentLimits.omega_rotate_pow
#print axioms ExponentLimits.omega_symm_iff_three_dvd
#print axioms ExponentLimits.omega_symm_breaks_at_five
#print axioms ExponentLimits.rootBranch_symm_iff_three_dvd
#print axioms ExponentLimits.exponent_lattice_is_top
#print axioms ExponentLimits.multiple_exceeds_bound

end ExponentLimits
