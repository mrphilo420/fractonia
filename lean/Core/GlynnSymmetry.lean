import Mathlib
import Core.GlynnCorrespondence
/-!
# Symmetries of the filled set

The correspondence `(w-c)^(2n) = z^(3n)` is invariant under `z ↦ ω z` for a cube
root of unity `ω`, because `(ω z)^3 = z^3`. It is invariant under conjugation
when `c` is real. Both give inclusions of `K n c` into itself.
-/

namespace GlynnSymmetry

open GlynnCorrespondence

/-- Multiplication by a cube root of unity preserves the filled set. -/
theorem K_omega_invariant (n : ℕ) (c : ℂ) (ω : ℂ) (hω : ω ^ 3 = 1) :
    ∀ z : ℂ, z ∈ K n c → ω * z ∈ K n c := by
  rintro z ⟨u, h0, hb, R, hR⟩
  have h3 : (ω * z) ^ 3 = z ^ 3 := by
    rw [mul_pow, hω, one_mul]
  have hpow : ∀ m : ℕ, (ω * z) ^ (3 * m) = z ^ (3 * m) := by
    intro m
    calc (ω * z) ^ (3 * m) = ((ω * z) ^ 3) ^ m := by rw [pow_mul]
      _ = (z ^ 3) ^ m := by rw [h3]
      _ = z ^ (3 * m) := by rw [pow_mul]
  refine ⟨fun k => if k = 0 then ω * z else u k, by simp, ?_, R, ?_⟩
  · intro k
    cases k with
    | zero =>
        show BranchN n c (ω * z) (u 1)
        unfold BranchN
        rw [hb 0, hpow n, h0]
    | succ k =>
        show BranchN n c (u (k + 1)) (u (k + 2))
        exact hb (k + 1)
  · have hωn : ‖ω‖ = 1 := by
      have hcube : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num : (3 : ℕ) ≠ 0)).1 hcube
    intro k
    cases k with
    | zero =>
        show ‖ω * z‖ ≤ R
        rw [norm_mul, hωn, one_mul, ← h0]
        exact hR 0
    | succ k => exact hR (k + 1)

/-- Conjugation preserves the filled set when `c` is real. -/
theorem K_conj_invariant (n : ℕ) (c : ℂ) (hc : star c = c) :
    ∀ z : ℂ, z ∈ K n c → star z ∈ K n c := by
  rintro z ⟨u, h0, hb, R, hR⟩
  have hc' : ∀ w : ℂ, star (w - c) = star w - c := by
    intro w
    rw [star_sub, hc]
  refine ⟨fun k => star (u k), by simp [h0], ?_, R, ?_⟩
  · intro k
    show BranchN n c (star (u k)) (star (u (k + 1)))
    unfold BranchN
    rw [← hc' (u (k + 1)), ← star_pow, hb k, ← star_pow]
  · intro k
    show ‖star (u k)‖ ≤ R
    rw [norm_star]
    exact hR k

#print axioms GlynnSymmetry.K_omega_invariant
#print axioms GlynnSymmetry.K_conj_invariant

end GlynnSymmetry
