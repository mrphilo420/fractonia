import Mathlib

/-!
# The base-3 fingerprint behind the freeness lemma

For the three inverse branches `ψ_j(w) = ω^j (w - c_M)^{2/3}`, the leading
coefficient of a composition of length `n` at infinity is
`exp(2πi * Σ j_k 2^{k-1} / 3^k)`.  This module proves the arithmetic core:
distinct digit lists in `{0,1,2}` give distinct fingerprints.

The analytic step (that the leading coefficient of the composition is this
fingerprint) is not formalised here; it is the Puiseux expansion at infinity.
-/


namespace Glynn

/-- The base-3 fingerprint `Σ j_k 2^{k-1} 3^{n-k}` of a digit list. -/
def fpSum : List ℤ → ℤ
  | [] => 0
  | d :: ds => d * 3 ^ ds.length + 2 * fpSum ds

lemma fpSum_append (l : List ℤ) (d : ℤ) :
    fpSum (l ++ [d]) = d * 2 ^ l.length + 3 * fpSum l := by
  induction l with
  | nil => simp [fpSum]
  | cons a as ih =>
    simp only [List.cons_append, fpSum, List.length_cons, List.length_append,
      List.length_nil, Nat.zero_add]
    rw [ih, pow_succ, pow_succ]
    ring

lemma digit_eq_of_dvd_sub {a a' : ℤ}
    (ha : a = 0 ∨ a = 1 ∨ a = 2)
    (ha' : a' = 0 ∨ a' = 1 ∨ a' = 2)
    (h : (3 : ℤ) ∣ a - a') : a = a' := by
  obtain ⟨k, hk⟩ := h
  have ha0 : 0 ≤ a := by rcases ha with rfl | rfl | rfl <;> norm_num
  have ha2 : a ≤ 2 := by rcases ha with rfl | rfl | rfl <;> norm_num
  have ha'0 : 0 ≤ a' := by rcases ha' with rfl | rfl | rfl <;> norm_num
  have ha'2 : a' ≤ 2 := by rcases ha' with rfl | rfl | rfl <;> norm_num
  omega

/-- Distinct digit lists have distinct base-3 fingerprints. -/
lemma fingerprint_injective : ∀ (l l' : List ℤ),
    (∀ d ∈ l, d = 0 ∨ d = 1 ∨ d = 2) →
    (∀ d ∈ l', d = 0 ∨ d = 1 ∨ d = 2) →
    l.length = l'.length →
    (3 : ℤ) ^ l.length ∣ fpSum l - fpSum l' →
    l = l' := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro l' _ _ hlen _
    cases l' with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l a ih =>
    intro l' hl hl' hlen hdiv
    rcases List.eq_nil_or_concat l' with hnil | ⟨l0, a0, hconcat⟩
    · rw [hnil] at hlen
      simp at hlen
    · rw [hconcat, List.concat_eq_append] at hl' hlen hdiv ⊢
      simp only [List.length_append, List.length_singleton] at hlen
      have hlen' : l.length = l0.length := by omega
      rw [fpSum_append, fpSum_append] at hdiv
      rw [← hlen'] at hdiv
      rw [List.length_append, List.length_singleton] at hdiv
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := hl a (by simp)
      have ha0 : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 := hl' a0 (by simp)
      have hl0 : ∀ d ∈ l, d = 0 ∨ d = 1 ∨ d = 2 :=
        fun d hd => hl d (by simp [hd])
      have hl0' : ∀ d ∈ l0, d = 0 ∨ d = 1 ∨ d = 2 :=
        fun d hd => hl' d (by simp [hd])
      have h3 : (3 : ℤ) ∣
          (a * 2 ^ l.length + 3 * fpSum l) - (a0 * 2 ^ l.length + 3 * fpSum l0) :=
        dvd_trans (pow_dvd_pow (3 : ℤ) (show 1 ≤ l.length + 1 by omega)) hdiv
      have hdiff : (a * 2 ^ l.length + 3 * fpSum l) -
            (a0 * 2 ^ l.length + 3 * fpSum l0)
          = (a - a0) * 2 ^ l.length + 3 * (fpSum l - fpSum l0) := by ring
      rw [hdiff] at h3
      have h3a : (3 : ℤ) ∣ (a - a0) * 2 ^ l.length := by
        have h3b : (3 : ℤ) ∣ 3 * (fpSum l - fpSum l0) := dvd_mul_right 3 _
        rw [add_comm] at h3
        exact (Int.dvd_add_right h3b).mp h3
      have h3a' : (3 : ℤ) ∣ a - a0 := by
        rcases Int.prime_three.dvd_mul.mp h3a with h | h
        · exact h
        · have h2 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow h
          norm_num at h2
      have haa0 : a = a0 := digit_eq_of_dvd_sub ha ha0 h3a'
      have hdiv' : (3 : ℤ) ^ l.length ∣ fpSum l - fpSum l0 := by
        rw [haa0] at hdiv
        have heq : (a0 * 2 ^ l.length + 3 * fpSum l) -
              (a0 * 2 ^ l.length + 3 * fpSum l0)
            = 3 * (fpSum l - fpSum l0) := by ring
        rw [heq] at hdiv
        have h3pow : (3 : ℤ) ^ l.length * 3 ∣ 3 * (fpSum l - fpSum l0) := by
          rwa [pow_succ] at hdiv
        rwa [mul_comm ((3 : ℤ) ^ l.length) 3,
          mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)] at h3pow
      have hll0 : l = l0 := ih l0 hl0 hl0' hlen' hdiv'
      rw [hll0, haa0]

end Glynn
