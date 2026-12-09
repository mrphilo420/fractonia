import Mathlib

/-!
# The uniformizer of the (3,2) correspondence

The normalization surface

  `Sigma c = { (z,w) : (w - c)^2 = z^3 }`

is uniformized by

  `phi c t = (t^2, c + t^3)`.

This module proves:

* `phi` is injective and surjective, hence a bijection `C_t -> Sigma c`;
* the inverse chart `z^2/(w-c)` (away from the cusp);
* the `mu_6` equivariance `phi (zeta * t) = T zeta (phi t)`, where
  `T zeta (z,w) = (zeta^2 z, c + zeta^3 (w-c))`;
* the deck-group laws `T zeta ∘ T eta = T (zeta*eta)` and `T zeta^6 = id`.

The covering-space/topological part of the Julia--Glynn homeomorphism
(`julia-glynn-homeomorphism.md`) is not in Mathlib at the pinned revision;
this module supplies the algebraic half.

No `sorry`; the audit is at the bottom.
-/

set_option autoImplicit false

namespace Uniformizer

open Complex

noncomputable section

/-- The normalization surface of `(w - c)^2 = z^3`. -/
def Sigma (c : ℂ) : Type := {p : ℂ × ℂ // (p.2 - c) ^ 2 = p.1 ^ 3}

instance (c : ℂ) : TopologicalSpace (Sigma c) :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // (p.2 - c) ^ 2 = p.1 ^ 3})

/-- The uniformizer `t ↦ (t^2, c + t^3)`. -/
def phi (c : ℂ) (t : ℂ) : Sigma c :=
  ⟨(t ^ 2, c + t ^ 3), by ring⟩

/-- The uniformizer is injective. -/
lemma phi_injective (c : ℂ) : Function.Injective (phi c) := by
  intro t s h
  have h1 : t ^ 2 = s ^ 2 := congrArg (fun p : Sigma c => p.val.1) h
  have h2 : t ^ 3 = s ^ 3 := by
    have := congrArg (fun p : Sigma c => p.val.2) h
    simpa [phi] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h3 | h3
  · exact h3
  · rw [h3] at h2 ⊢
    have h2' : -s ^ 3 = s ^ 3 := by
      have h := h2
      ring_nf at h ⊢
      exact h
    have h5 : s ^ 3 = 0 := by
      linear_combination (-1 / 2 : ℂ) * h2'
    have h4 : s = 0 := (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h5
    simp [h4]

/-- The uniformizer is surjective. -/
lemma phi_surjective (c : ℂ) : Function.Surjective (phi c) := by
  rintro ⟨⟨z, w⟩, h⟩
  have hrel : (w - c) ^ 2 = z ^ 3 := h
  by_cases hw : w = c
  · have hz : z = 0 := by
      rw [hw] at hrel
      simp at hrel
      exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hrel.symm
    refine ⟨0, ?_⟩
    apply Subtype.ext
    show (0 ^ 2, c + 0 ^ 3) = (z, w)
    simp [hw, hz]
  · have hz : z ≠ 0 := by
      intro hz
      rw [hz] at hrel
      simp at hrel
      exact hw (sub_eq_zero.mp hrel)
    refine ⟨z ^ 2 / (w - c), ?_⟩
    apply Subtype.ext
    show ((z ^ 2 / (w - c)) ^ 2, c + (z ^ 2 / (w - c)) ^ 3) = (z, w)
    simp only [Prod.mk.injEq]
    constructor
    · field_simp [hw]
      rw [hrel]
    · field_simp [hw]
      have h6 : z ^ 6 = (w - c) ^ 4 := by
        rw [show z ^ 6 = (z ^ 3) ^ 2 by ring, ← hrel]
        ring
      rw [h6]
      ring

/-- The uniformizer is a bijection onto the surface. -/
lemma phi_bijective (c : ℂ) : Function.Bijective (phi c) :=
  ⟨phi_injective c, phi_surjective c⟩

/-- The deck transformation `T_zeta`. -/
def T (c ζ : ℂ) (p : Sigma c) : Sigma c :=
  ⟨(ζ ^ 2 * p.val.1, c + ζ ^ 3 * (p.val.2 - c)), by
    have h := p.property
    calc
      (c + ζ ^ 3 * (p.val.2 - c) - c) ^ 2 = (ζ ^ 3 * (p.val.2 - c)) ^ 2 := by ring
      _ = ζ ^ 6 * (p.val.2 - c) ^ 2 := by ring
      _ = ζ ^ 6 * p.val.1 ^ 3 := by rw [h]
      _ = (ζ ^ 2 * p.val.1) ^ 3 := by ring⟩

/-- Equivariance: `phi (zeta * t) = T zeta (phi t)`. -/
lemma phi_equivariant (c ζ t : ℂ) :
    T c ζ (phi c t) = phi c (ζ * t) := by
  apply Subtype.ext
  simp only [T, phi, Prod.mk.injEq]
  constructor <;> ring

/-- The deck transformations compose. -/
lemma T_mul (c ζ η : ℂ) (p : Sigma c) :
    T c ζ (T c η p) = T c (ζ * η) p := by
  apply Subtype.ext
  simp only [T, Prod.mk.injEq]
  constructor <;> ring

/-- The identity deck transformation. -/
lemma T_one (c : ℂ) (p : Sigma c) : T c 1 p = p := by
  apply Subtype.ext
  simp [T]

/-- A sixth root of unity acts trivially. -/
lemma T_six (c ζ : ℂ) (hζ : ζ ^ 6 = 1) (p : Sigma c) :
    T c ζ (T c ζ (T c ζ (T c ζ (T c ζ (T c ζ p))))) = p := by
  rw [T_mul, T_mul, T_mul, T_mul, T_mul]
  have hζ' : ζ * ζ * ζ * ζ * ζ * ζ = 1 := by
    have h := hζ
    ring_nf at h ⊢
    exact h
  rw [hζ']
  exact T_one c p

/-- The action is free when `zeta` is a nontrivial root of unity: if
`T zeta` fixes a point off the cusp, then `zeta = 1`. -/
lemma T_eq_self {c ζ : ℂ} {p : Sigma c}
    (hp : p.val.1 ≠ 0) (h : T c ζ p = p) : ζ = 1 := by
  have h1 : ζ ^ 2 * p.val.1 = p.val.1 := by
    have := congrArg (fun q : Sigma c => q.val.1) h
    simpa [T] using this
  have h2 : ζ ^ 2 = 1 := by
    exact mul_right_cancel₀ hp (by simpa [one_mul] using h1)
  have h3 : ζ ^ 3 = ζ := by
    have hζ2 : ζ ^ 2 = 1 := h2
    calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
      _ = ζ := by rw [hζ2, one_mul]
  have h4 : ζ * (p.val.2 - c) = p.val.2 - c := by
    have hw := congrArg (fun q : Sigma c => q.val.2) h
    simp only [T] at hw
    have h4' : ζ ^ 3 * (p.val.2 - c) = p.val.2 - c := by
      have h'' : c + ζ ^ 3 * (p.val.2 - c) = c + (p.val.2 - c) := by
        rw [hw]
        ring
      exact add_left_cancel h''
    simpa [h3] using h4'
  -- p is not the cusp, so w - c ≠ 0, hence ζ = 1
  have hwc : p.val.2 - c ≠ 0 := by
    intro hwc
    have hsq : p.val.1 ^ 3 = 0 := by
      rw [← p.property, hwc]
      ring
    exact hp ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hsq)
  have h4' : ζ * (p.val.2 - c) = 1 * (p.val.2 - c) := by
    simpa using h4
  exact mul_right_cancel₀ hwc h4'

end

end Uniformizer

#print axioms Uniformizer.phi_injective
#print axioms Uniformizer.phi_surjective
#print axioms Uniformizer.phi_bijective
#print axioms Uniformizer.phi_equivariant
#print axioms Uniformizer.T_mul
#print axioms Uniformizer.T_one
#print axioms Uniformizer.T_six
#print axioms Uniformizer.T_eq_self
