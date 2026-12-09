import Mathlib
import Dimension.GlynnDimension
import Cusp.GlynnCusp
import Core.GlynnZero
/-!
# The bounded forward orbit of `0` at `c_M`

Every bounded forward orbit of `0` under `(w - c_M)^2 = z^3` stays in
`{0, c_M, c̄_M}`. The child of `0` is `c_M`; the children of `c_M` and
`c̄_M` are `c̄_M` and the escaping point `e = 3/2 - (9√3/2)i`, and `e` is not
in the filled set. This is the tree induction behind the finite exceptional
set `R ∩ J = {0, c_M, c̄_M}`.
-/

namespace GlynnPostcritical

open Complex GlynnDimension

/-- The escaping postcritical point. -/
noncomputable def e : ℂ := (3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I

lemma A_sq : (((3 * Real.sqrt 3 : ℝ) : ℂ) * I) ^ 2 = -27 := by
  calc (((3 * Real.sqrt 3 : ℝ) : ℂ) * I) ^ 2
      = 9 * (((Real.sqrt 3 : ℂ)) ^ 2) * (I ^ 2) := by
        push_cast
        ring
    _ = -27 := by
        rw [GlynnCusp.sqrt3_sq_complex, show I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
        norm_num

/-- If `z` is `c_M` or `c̄_M`, its children are `c̄_M` and `e`. -/
lemma branch_roots {z w : ℂ} (hz : z = cM ∨ z = cMfixed)
    (hb : Branch32 cM z w) : w = cMfixed ∨ w = e := by
  have hzcube : z ^ 3 = -27 := by
    rcases hz with rfl | rfl
    · exact GlynnCusp.cM_cube
    · exact GlynnCusp.cMfixed_cube
  unfold Branch32 at hb
  have hsq : (w - cM) ^ 2 = -27 := by
    rw [hb, hzcube]
  let A : ℂ := ((3 * Real.sqrt 3 : ℝ) : ℂ) * I
  have hA : A ^ 2 = -27 := by
    dsimp [A]
    exact A_sq
  have hfac : (w - cM - A) * (w - cM + A) = 0 := by
    have h2 : (w - cM) ^ 2 = A ^ 2 := by rw [hsq, hA]
    calc (w - cM - A) * (w - cM + A) = (w - cM) ^ 2 - A ^ 2 := by ring
      _ = 0 := by rw [h2]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have h1 : w - cM = A := sub_eq_zero.mp h
    have hw : w = cM + A := by
      calc w = (w - cM) + cM := by ring
        _ = A + cM := by rw [h1]
        _ = cM + A := by ring
    rw [hw]
    dsimp [A]
    simp [GlynnDimension.cM, GlynnDimension.cMfixed]
    ring
  · right
    have h1 : w - cM = -A := eq_neg_of_add_eq_zero_left h
    have hw : w = cM - A := by
      calc w = (w - cM) + cM := by ring
        _ = -A + cM := by rw [h1]
        _ = cM - A := by ring
    rw [hw]
    dsimp [A, e]
    simp [GlynnDimension.cM]
    ring

/-- Every bounded forward orbit of `0` stays in `{0, c_M, c̄_M}`. -/
theorem forward_orbit_trichotomy {u : ℕ → ℂ} (h0 : u 0 = 0)
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1)))
    (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∀ n, u n = 0 ∨ u n = cM ∨ u n = cMfixed := by
  intro n
  induction n with
  | zero => exact Or.inl h0
  | succ n ih =>
      rcases ih with h | h | h
      · -- u n = 0: the only child is c_M.
        right; left
        have hb0 := hb n
        unfold Branch32 at hb0
        rw [h, zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at hb0
        have hzero : u (n + 1) - cM = 0 := sq_eq_zero_iff.mp hb0
        exact sub_eq_zero.mp hzero
      · -- u n = c_M: children c̄_M or e; e is excluded.
        have hroots := branch_roots (Or.inl h) (hb n)
        rcases hroots with hw | hw
        · right; right; exact hw
        · exfalso
          have he_mem : e ∈ Filled32 cM := by
            refine ⟨fun k => u (n + 1 + k), ?_, ?_, R, ?_⟩
            · simp [hw]
            · intro k
              have := hb (n + 1 + k)
              simpa [Nat.add_assoc] using this
            · intro k
              simpa using hR (n + 1 + k)
          exact GlynnCusp.escaping_postcritical_not_mem he_mem
      · -- u n = c̄_M: the same two children, e excluded.
        have hroots := branch_roots (Or.inr h) (hb n)
        rcases hroots with hw | hw
        · right; right; exact hw
        · exfalso
          have he_mem : e ∈ Filled32 cM := by
            refine ⟨fun k => u (n + 1 + k), ?_, ?_, R, ?_⟩
            · simp [hw]
            · intro k
              have := hb (n + 1 + k)
              simpa [Nat.add_assoc] using this
            · intro k
              simpa using hR (n + 1 + k)
          exact GlynnCusp.escaping_postcritical_not_mem he_mem

#print axioms GlynnPostcritical.forward_orbit_trichotomy
#print axioms GlynnPostcritical.branch_roots

end GlynnPostcritical
