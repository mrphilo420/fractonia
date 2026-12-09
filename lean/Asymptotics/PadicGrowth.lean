import Mathlib

/-!
# Growth of bounded orbits over a nonarchimedean field

Let `v` be a nonarchimedean absolute value on a field `K`, and suppose
`1 < v c`. If `z 0 = c` and `(z (n+1) - c)^q = (z n)^p` with `p > q ≥ 1`, then
`1 < v (z n)` for every `n`, and `v (z n)` is strictly increasing.

This is the p-adic shadow of the complex escape lemma: over a nonarchimedean
field the ultrametric inequality makes the growth immediate.
-/

namespace PadicGrowth

variable {K : Type*} [Field K]

/-- Strict ultrametric inequality: if `v b < v a` then `v (a + b) = v a`. -/
theorem add_eq_left_of_lt (v : AbsoluteValue K ℝ)
    (hv : ∀ a b : K, v (a + b) ≤ max (v a) (v b))
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  have hle : v (a + b) ≤ v a := by
    have h1 := hv a b
    rwa [max_eq_left (le_of_lt h)] at h1
  have hge : v a ≤ v (a + b) := by
    by_contra hlt
    have hlt' : v (a + b) < v a := not_le.mp hlt
    have hsplit : a = (a + b) + (-b) := by ring
    have h1 : v a ≤ max (v (a + b)) (v b) := by
      calc v a = v ((a + b) + (-b)) := congrArg v hsplit
        _ ≤ max (v (a + b)) (v (-b)) := hv _ _
        _ = max (v (a + b)) (v b) := by rw [AbsoluteValue.map_neg]
    have h2 : max (v (a + b)) (v b) < v a := max_lt hlt' h
    linarith
  exact le_antisymm hle hge

/-- The invariant `1 < v (z n)` for a bounded orbit over a nonarchimedean field. -/
theorem padic_growth
    (v : AbsoluteValue K ℝ) (hv : ∀ a b : K, v (a + b) ≤ max (v a) (v b))
    (c : K) (p q : ℕ) (hq : 0 < q) (hpq : q < p)
    (hR : 1 < v c)
    (z : ℕ → K) (hz0 : z 0 = c)
    (hrel : ∀ n, (z (n + 1) - c) ^ q = (z n) ^ p) :
    ∀ n, 1 < v (z n) := by
  have hqne : q ≠ 0 := hq.ne'
  have hmain : ∀ n, 1 < v (z n) ∧ v c ≤ v (z n) := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa [hz0] using hR
        · simp [hz0]
    | succ n ih =>
        obtain ⟨h1, h2⟩ := ih
        set u : K := z (n + 1) - c with hu
        have hpow : (v u) ^ q = (v (z n)) ^ p := by
          have h := congrArg v (hrel n)
          simpa [hu, map_pow] using h
        have hlt : (v (z n)) ^ q < (v (z n)) ^ p :=
          (pow_lt_pow_iff_right₀ h1).2 hpq
        have hlt' : (v (z n)) ^ q < (v u) ^ q := by
          rw [hpow]
          exact hlt
        have hvu_gt : v (z n) < v u :=
          (pow_lt_pow_iff_left₀ (v.nonneg _) (v.nonneg _) hqne).1 hlt'
        have hzsucc : v (z (n + 1)) = v u := by
          have hzc : z (n + 1) = u + c := by rw [hu]; ring
          rw [hzc]
          exact add_eq_left_of_lt v hv (lt_of_le_of_lt h2 hvu_gt)
        constructor
        · rw [hzsucc]
          exact lt_trans h1 hvu_gt
        · rw [hzsucc]
          exact le_trans h2 (le_of_lt hvu_gt)
  exact fun n => (hmain n).1

#print axioms PadicGrowth.add_eq_left_of_lt
#print axioms PadicGrowth.padic_growth

end PadicGrowth
