import Mathlib

/-!
# Non-coprime `(2q, q)` transversality: the `(ℓ,n) = (2,1)`, `η = -1` case

At `p = 2q` the branch labels are `q`-th roots of unity.  In the
`(ℓ,n) = (2,1)` seam case `z₂ = -z₁`, the derivative factorizes and the
resultant of the two orbit equations is
`θ² ξ² (θ² + 11 θ ξ - ξ²)`.  Since `θ` and `ξ` are roots of unity, the last
factor cannot vanish.  Hence `w' ≠ 0`.

The proof here is the algebraic core: the Bézout identity replaces the
resultant computation.
-/

namespace Transversality

/-- No root of unity satisfies `ρ² + 11ρ - 1 = 0`. -/
lemma no_root_of_unity_quadratic {q : ℕ} (hq : q ≠ 0) {ρ : ℂ}
    (hρ : ρ ^ q = 1) (hquad : ρ ^ 2 + 11 * ρ - 1 = 0) : False := by
  have hnorm : ‖ρ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hρ hq
  have hρne : ρ ≠ 0 := by
    intro h
    subst h
    rw [zero_pow hq] at hρ
    norm_num at hρ
  have hinv : ρ⁻¹ = (starRingEnd ℂ) ρ := Complex.inv_eq_conj hnorm
  have hconj : (starRingEnd ℂ) ρ ^ 2 + 11 * (starRingEnd ℂ) ρ - 1 = 0 := by
    have := congrArg (starRingEnd ℂ) hquad
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using this
  rw [← hinv] at hconj
  have h2 : 1 + 11 * ρ - ρ ^ 2 = 0 := by
    have h := congrArg (fun z => ρ ^ 2 * z) hconj
    field_simp at h ⊢
    linear_combination h
  have h3 : 22 * ρ = 0 := by linear_combination hquad + h2
  have h22 : (22 : ℂ) ≠ 0 := by norm_num
  exact hρne ((mul_eq_zero.mp h3).resolve_left h22)

/-- The algebraic core of the `(ℓ,n) = (2,1)`, `η = -1` case at `p = 2q`. -/
theorem p2q_eta_minus_one_derivative_ne_zero
    (q : ℕ) (hq2 : 2 ≤ q)
    (a z1 z2 ζ1 ζ2 ζ3 : ℂ)
    (hζ1 : ζ1 ^ q = 1) (hζ2 : ζ2 ^ q = 1)
    (hz1 : z1 = a + ζ1 * a ^ 2)
    (hz2 : z2 = a + ζ2 * z1 ^ 2)
    (hz3 : a + ζ3 * z2 ^ 2 = z2)
    (hz21 : z2 = -z1) (hz1ne : z1 ≠ 0) :
    (1 + 2 * ζ3 * z2 * (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a)))
      - (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a)) ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  -- From the closure and the second step, `ζ₃ = ζ₂`.
  have ha : a = z2 - ζ2 * z1 ^ 2 := by linear_combination -hz2
  have hz3' : ζ3 * z2 ^ 2 = ζ2 * z1 ^ 2 := by
    have := hz3
    rw [ha] at this
    linear_combination this
  have hz2sq : z2 ^ 2 = z1 ^ 2 := by rw [hz21]; ring
  rw [hz2sq] at hz3'
  have hζ32 : ζ3 = ζ2 := by
    have h : (ζ3 - ζ2) * z1 ^ 2 = 0 := by linear_combination hz3'
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (pow_ne_zero 2 hz1ne)
  rw [hζ32] at *
  -- The parameter in terms of `u = z₁`.
  have ha' : a = -z1 - ζ2 * z1 ^ 2 := by
    rw [hz21] at ha
    linear_combination ha
  -- The cubic orbit equation.
  have hC : 2 + ζ2 * z1 - ζ1 * z1 * (1 + ζ2 * z1) ^ 2 = 0 := by
    have hz1C : z1 * (2 + ζ2 * z1 - ζ1 * z1 * (1 + ζ2 * z1) ^ 2) = 0 := by
      have h := hz1
      rw [ha'] at h
      linear_combination h
    exact (mul_eq_zero.mp hz1C).resolve_left hz1ne
  -- The factorization of the derivative.
  have hw : (1 + 2 * ζ2 * z2 * (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a)))
      - (1 + 2 * ζ2 * z1 * (1 + 2 * ζ1 * a))
      = 4 * z1 * ζ2 * (z1 * ζ2 + 1) *
          (2 * ζ1 * z1 ^ 2 * ζ2 + ζ1 * z1 - 1) := by
    rw [hz21, ha']
    ring
  -- The Bézout identity for the two orbit equations.
  have hbez :
      (ζ1 ^ 3 * ζ2 ^ 2 * (2 * ζ1 * z1 * ζ2 + ζ1 - 4 * z1 * ζ2 ^ 2 + 8 * ζ2)) *
        (2 + ζ2 * z1 - ζ1 * z1 * (1 + ζ2 * z1) ^ 2)
      + (ζ1 ^ 2 * ζ2 ^ 2 * (ζ1 ^ 2 * z1 ^ 2 * ζ2 ^ 2 + 2 * ζ1 ^ 2 * z1 * ζ2
          + ζ1 ^ 2 - 2 * ζ1 * z1 ^ 2 * ζ2 ^ 3 + ζ1 * z1 * ζ2 ^ 2
          + 5 * ζ1 * ζ2 + ζ2 ^ 2)) *
        (2 * ζ1 * z1 ^ 2 * ζ2 + ζ1 * z1 - 1)
      = ζ1 ^ 2 * ζ2 ^ 2 * (ζ1 ^ 2 + 11 * ζ1 * ζ2 - ζ2 ^ 2) := by
    ring
  have hζ1ne : ζ1 ≠ 0 := by
    intro h
    rw [h, zero_pow hq0] at hζ1
    norm_num at hζ1
  have hξne : ζ2 ≠ 0 := by
    intro h
    rw [h, zero_pow hq0] at hζ2
    norm_num at hζ2
  intro hw0
  -- If the derivative vanishes, the cubic's companion factor vanishes.
  have hL : 2 * ζ1 * z1 ^ 2 * ζ2 + ζ1 * z1 - 1 = 0 := by
    have hfac : 4 * z1 * ζ2 * (z1 * ζ2 + 1) *
        (2 * ζ1 * z1 ^ 2 * ζ2 + ζ1 * z1 - 1) = 0 := by
      rw [← hw, hw0]
    have huxi : z1 * ζ2 + 1 ≠ 0 := by
      intro h
      have h1 : 1 + ζ2 * z1 = 0 := by linear_combination h
      rw [h1] at hC
      have hfalse : (1 : ℂ) = 0 := by linear_combination hC - h1
      norm_num at hfalse
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hprod : 4 * z1 * ζ2 * (z1 * ζ2 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hz1ne) hξne) huxi
    exact (mul_eq_zero.mp hfac).resolve_left hprod
  -- The resultant `K = θ² ξ² (θ² + 11 θ ξ - ξ²)` vanishes.
  have hK : ζ1 ^ 2 * ζ2 ^ 2 * (ζ1 ^ 2 + 11 * ζ1 * ζ2 - ζ2 ^ 2) = 0 := by
    rw [← hbez, hC, hL]
    ring
  have hquad' : ζ1 ^ 2 + 11 * ζ1 * ζ2 - ζ2 ^ 2 = 0 := by
    have h12 : ζ1 ^ 2 * ζ2 ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hζ1ne) (pow_ne_zero 2 hξne)
    exact (mul_eq_zero.mp hK).resolve_left h12
  have hquad : (ζ1 / ζ2) ^ 2 + 11 * (ζ1 / ζ2) - 1 = 0 := by
    have h2 : ζ2 ≠ 0 := hξne
    calc
      (ζ1 / ζ2) ^ 2 + 11 * (ζ1 / ζ2) - 1
          = (ζ1 ^ 2 + 11 * ζ1 * ζ2 - ζ2 ^ 2) / ζ2 ^ 2 := by
            field_simp [h2]
      _ = 0 := by rw [hquad']; simp
  have hρ : (ζ1 / ζ2) ^ q = 1 := by
    rw [div_pow, hζ1, hζ2, div_one]
  exact no_root_of_unity_quadratic hq0 hρ hquad

end Transversality
