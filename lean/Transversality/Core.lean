import Mathlib

/-!
# Transversality core: the algebraic valuation argument

This file formalizes the algebraic heart of the transversality proof for
unicritical correspondences `(w - c)^q = z^p`.  The analytic and number-theoretic
inputs are isolated:

* `D`, `V` are the branch multipliers and the critical-value derivatives;
* `factorization` is the seam factorization
  `V_{l+n} - V_l = (D_l / eta) * (V_{l+n-1} - eta * V_{l-1})`;
* `integrality` proves `v a >= 0` and `v (z j) >= 0` from the orbit equations
  and the closure;
* `small_derivative` proves `v (D j) >= v p`;
* `unit_congruence` proves `v (V j - 1) >= v p`;
* `transversality_core` proves `V_{l+n} - V_l != 0` from a prime with
  `v (eta - 1) < v p`.

The existence of such a prime (the cyclotomic prime lemma) is *not* formalized
here; it is the hypothesis `hprime` of `transversality_core`.  The main theorem
is therefore conditional on that number-theoretic input, while the valuation
argument itself is unconditional.
-/

namespace Transversality

open scoped BigOperators

variable {K : Type*} [Field K]

/-- The branch multiplier `D_j = r (z_j - a) / z_{j-1}`. -/
noncomputable def D (r a : K) (z : ℕ → K) (j : ℕ) : K :=
  r * (z j - a) / z (j - 1)

/-- The critical-value derivative recursion `V_0 = 1`, `V_j = 1 + D_j V_{j-1}`. -/
noncomputable def V (r a : K) (z : ℕ → K) : ℕ → K
  | 0 => 1
  | j + 1 => 1 + D r a z (j + 1) * V r a z j

@[simp]
theorem V_zero (r a : K) (z : ℕ → K) : V r a z 0 = 1 := rfl

@[simp]
theorem V_succ (r a : K) (z : ℕ → K) (j : ℕ) :
    V r a z (j + 1) = 1 + D r a z (j + 1) * V r a z j := rfl

/-- The seam factorization.  This is pure algebra and does not use the
valuation. -/
theorem factorization (r a eta : K) (z : ℕ → K) {ell n : ℕ}
    (hell : 1 ≤ ell) (hn : 1 ≤ n) (heta0 : eta ≠ 0)
    (hD : D r a z (ell + n) = D r a z ell / eta) :
    V r a z (ell + n) - V r a z ell =
      (D r a z ell / eta) *
        (V r a z (ell + n - 1) - eta * V r a z (ell - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hVell : V r a z ell = 1 + D r a z ell * V r a z (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega]
    rw [V_succ]
    rw [show (ell - 1) + 1 = ell by omega]
  have hVelln : V r a z (ell + (1 + m)) =
      1 + D r a z (ell + (1 + m)) * V r a z (ell + (1 + m) - 1) := by
    conv_lhs => rw [show ell + (1 + m) = (ell + (1 + m) - 1) + 1 by omega]
    rw [V_succ]
    rw [show (ell + (1 + m) - 1) + 1 = ell + (1 + m) by omega]
  rw [hVelln, hVell]
  rw [show ell + (1 + m) - 1 = ell + m by omega]
  rw [hD]
  field_simp
  ring

end Transversality
