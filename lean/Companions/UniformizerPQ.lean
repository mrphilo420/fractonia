import Mathlib
import Core.GlynnDisks

/-!
# General `(p, q)` Bézout uniformization and symmetries

For coprime integers `p > q ≥ 1`, the correspondence surface
`SigmaPQ p q c = { (z, w) ∈ ℂ² : (w - c)^q = z^p }` is uniformized bijectively
by `phiPQ p q c t = (t^q, c + t^p)` via Bézout coefficients `a p + b q = 1`.

This module proves:
* `phiPQ_bijective`: `phiPQ` is a bijection onto `SigmaPQ p q c`;
* `phiPQ_equivariant` and `TPQ_eq_self`: `μ_{pq}` acts by deck
  transformations and acts freely off the cusp `(0, c)`;
* `Kpq_rotate_p`, `branch_sibling_q`, `Kpq_param_rotate`, `Kpq_param_conj`,
  and `Kpq_odd_odd_neg`: `μ_p` dynamical symmetry, `μ_q` target symmetry,
  `D_{p-q}` parameter symmetry, and `-1` central symmetry for odd `(p, q)`.

No `sorry`; the audit is at the bottom.
-/

set_option autoImplicit false

namespace UniformizerPQ

/-- The affine correspondence surface `{(z, w) ∈ ℂ² : (w - c)^q = z^p}`. -/
def SigmaPQ (p q : ℕ) (c : ℂ) : Type :=
  {x : ℂ × ℂ // (x.2 - c) ^ q = x.1 ^ p}

/-- The Bézout uniformization map `t ↦ (t^q, c + t^p)`. -/
def phiPQ (p q : ℕ) (c t : ℂ) : SigmaPQ p q c :=
  ⟨(t ^ q, c + t ^ p), by simp [← pow_mul, Nat.mul_comm]⟩

/-- The `μ_{pq}` deck transformation `(z, w) ↦ (ζ^q z, c + ζ^p (w - c))`. -/
def TPQ (p q : ℕ) (c ζ : ℂ) (x : SigmaPQ p q c) : SigmaPQ p q c :=
  ⟨(ζ ^ q * x.1.1, c + ζ ^ p * (x.1.2 - c)), by
    simp only [add_sub_cancel_left, mul_pow, x.2, ← pow_mul, Nat.mul_comm p q]⟩

/-- Bézout identity `(p : ℤ) * gcdA p q + (q : ℤ) * gcdB p q = 1`. -/
private lemma bezout_pq {p q : ℕ} (hcop : Nat.Coprime p q) :
    (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  exact h.symm

/-- Two units in `ℂˣ` with equal `p`-th and `q`-th powers are equal. -/
private lemma units_eq_of_pow_eq {p q : ℕ} (hcop : Nat.Coprime p q) {u v : ℂˣ}
    (hp : u ^ (p : ℤ) = v ^ (p : ℤ)) (hq : u ^ (q : ℤ) = v ^ (q : ℤ)) :
    u = v := by
  have hbez := bezout_pq hcop
  calc u = u ^ (1 : ℤ) := (zpow_one u).symm
    _ = u ^ ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by rw [hbez]
    _ = (u ^ (p : ℤ)) ^ Nat.gcdA p q * (u ^ (q : ℤ)) ^ Nat.gcdB p q := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = (v ^ (p : ℤ)) ^ Nat.gcdA p q * (v ^ (q : ℤ)) ^ Nat.gcdB p q := by
        rw [hp, hq]
    _ = v ^ ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by
        rw [zpow_add, zpow_mul, zpow_mul]
    _ = v ^ (1 : ℤ) := by rw [hbez]
    _ = v := zpow_one v

/-- Bézout unit witness `ut = uw^a * uz^b` satisfies `ut^q = uz` and `ut^p = uw`.
The Bézout coefficients `Nat.gcdA`/`Nat.gcdB` are integers, so all exponents
below are `zpow` exponents. -/
private lemma bezout_unit_witness {p q : ℕ} (hcop : Nat.Coprime p q) {uz uw : ℂˣ}
    (hrel : uw ^ (q : ℤ) = uz ^ (p : ℤ)) :
    let ut := uw ^ Nat.gcdA p q * uz ^ Nat.gcdB p q
    ut ^ (q : ℤ) = uz ∧ ut ^ (p : ℤ) = uw := by
  intro ut
  have hbez := bezout_pq hcop
  refine ⟨?_, ?_⟩
  · calc ut ^ (q : ℤ)
        = (uw ^ Nat.gcdA p q) ^ (q : ℤ) * (uz ^ Nat.gcdB p q) ^ (q : ℤ) :=
            mul_zpow _ _ _
      _ = uw ^ (Nat.gcdA p q * (q : ℤ)) * uz ^ (Nat.gcdB p q * (q : ℤ)) := by
            rw [zpow_mul, zpow_mul]
      _ = uw ^ ((q : ℤ) * Nat.gcdA p q) * uz ^ ((q : ℤ) * Nat.gcdB p q) := by
            rw [mul_comm (Nat.gcdA p q) (q : ℤ), mul_comm (Nat.gcdB p q) (q : ℤ)]
      _ = (uw ^ (q : ℤ)) ^ Nat.gcdA p q * (uz ^ (q : ℤ)) ^ Nat.gcdB p q := by
            rw [zpow_mul, zpow_mul]
      _ = (uz ^ (p : ℤ)) ^ Nat.gcdA p q * (uz ^ (q : ℤ)) ^ Nat.gcdB p q := by
            rw [hrel]
      _ = uz ^ ((p : ℤ) * Nat.gcdA p q) * uz ^ ((q : ℤ) * Nat.gcdB p q) := by
            rw [zpow_mul, zpow_mul]
      _ = uz ^ ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by
            rw [← zpow_add]
      _ = uz := by rw [hbez, zpow_one]
  · calc ut ^ (p : ℤ)
        = (uw ^ Nat.gcdA p q) ^ (p : ℤ) * (uz ^ Nat.gcdB p q) ^ (p : ℤ) :=
            mul_zpow _ _ _
      _ = uw ^ (Nat.gcdA p q * (p : ℤ)) * uz ^ (Nat.gcdB p q * (p : ℤ)) := by
            rw [zpow_mul, zpow_mul]
      _ = uw ^ ((p : ℤ) * Nat.gcdA p q) * uz ^ ((p : ℤ) * Nat.gcdB p q) := by
            rw [mul_comm (Nat.gcdA p q) (p : ℤ), mul_comm (Nat.gcdB p q) (p : ℤ)]
      _ = uw ^ ((p : ℤ) * Nat.gcdA p q) * (uz ^ (p : ℤ)) ^ Nat.gcdB p q := by
            conv_rhs => rw [← zpow_mul]
      _ = uw ^ ((p : ℤ) * Nat.gcdA p q) * (uw ^ (q : ℤ)) ^ Nat.gcdB p q := by
            rw [← hrel]
      _ = uw ^ ((p : ℤ) * Nat.gcdA p q) * uw ^ ((q : ℤ) * Nat.gcdB p q) := by
            rw [← zpow_mul]
      _ = uw ^ ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by
            rw [← zpow_add]
      _ = uw := by rw [hbez, zpow_one]

/-- `phiPQ` is injective for coprime `p, q > 0`. -/
theorem phiPQ_injective {q : ℕ} (p : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (c : ℂ) :
    Function.Injective (phiPQ p q c) := by
  intro t s hts
  have h1 : t ^ q = s ^ q := congrArg (fun y ↦ y.1.1) hts
  have h2 : t ^ p = s ^ p := add_left_cancel (congrArg (fun y ↦ y.1.2) hts)
  by_cases ht : t = 0
  · subst ht
    rw [zero_pow hq.ne'] at h1
    exact ((pow_eq_zero_iff hq.ne').mp h1.symm).symm
  · have hs : s ≠ 0 := fun hs0 ↦ by
      rw [hs0, zero_pow hq.ne'] at h1
      exact ht ((pow_eq_zero_iff hq.ne').mp h1)
    have hu := units_eq_of_pow_eq hcop (u := Units.mk0 t ht) (v := Units.mk0 s hs)
      (Units.ext (by simpa using h2)) (Units.ext (by simpa using h1))
    exact congrArg Units.val hu

/-- `phiPQ` is surjective onto `SigmaPQ p q c` for coprime `p, q > 0`. -/
theorem phiPQ_surjective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (c : ℂ) :
    Function.Surjective (phiPQ p q c) := by
  rintro ⟨⟨z, w⟩, hzw⟩
  change (w - c) ^ q = z ^ p at hzw
  by_cases hz : z = 0
  · subst hz
    rw [zero_pow hp.ne'] at hzw
    have hw : w = c := sub_eq_zero.mp ((pow_eq_zero_iff hq.ne').mp hzw)
    subst hw
    refine ⟨0, Subtype.ext ?_⟩
    simp [phiPQ, zero_pow hq.ne', zero_pow hp.ne']
  · have hwc : w - c ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq.ne'] at hzw
      exact hz ((pow_eq_zero_iff hp.ne').mp hzw.symm)
    have hrel : Units.mk0 (w - c) hwc ^ (q : ℤ) = Units.mk0 z hz ^ (p : ℤ) := by
      apply Units.ext
      simpa using hzw
    obtain ⟨hq', hp'⟩ := bezout_unit_witness hcop
      (uz := Units.mk0 z hz) (uw := Units.mk0 (w - c) hwc) hrel
    let t : ℂ := ((Units.mk0 (w - c) hwc ^ Nat.gcdA p q *
        Units.mk0 z hz ^ Nat.gcdB p q : ℂˣ) : ℂ)
    refine ⟨t, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · have htq : t ^ q = z := by
        simpa [t, zpow_natCast] using congrArg Units.val hq'
      simpa [phiPQ] using htq
    · have htp : t ^ p = w - c := by
        simpa [t, zpow_natCast] using congrArg Units.val hp'
      simp [phiPQ, htp]

/-- `phiPQ` is a bijection onto `SigmaPQ p q c`. -/
theorem phiPQ_bijective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (c : ℂ) :
    Function.Bijective (phiPQ p q c) :=
  ⟨phiPQ_injective p hq hcop c, phiPQ_surjective hp hq hcop c⟩

/-- Deck equivariance: scaling `t` by `ζ` acts as `TPQ p q c ζ`. -/
theorem phiPQ_equivariant (p q : ℕ) (c ζ t : ℂ) :
    phiPQ p q c (ζ * t) = TPQ p q c ζ (phiPQ p q c t) := by
  apply Subtype.ext
  simp [phiPQ, TPQ, mul_pow]

/-- Composition of deck transformations. -/
theorem TPQ_mul (p q : ℕ) (c ζ₁ ζ₂ : ℂ) (x : SigmaPQ p q c) :
    TPQ p q c ζ₁ (TPQ p q c ζ₂ x) = TPQ p q c (ζ₁ * ζ₂) x := by
  apply Subtype.ext
  ext <;> simp [TPQ, mul_pow] <;> ring

/-- Identity deck transformation. -/
theorem TPQ_one (p q : ℕ) (c : ℂ) (x : SigmaPQ p q c) :
    TPQ p q c 1 x = x := by
  apply Subtype.ext
  ext <;> simp [TPQ]

/-- Any `pq`-th root of unity acts trivially when raised to `p * q`. -/
theorem TPQ_pow_pq (p q : ℕ) (c ζ : ℂ) (hζ : ζ ^ (p * q) = 1) (x : SigmaPQ p q c) :
    TPQ p q c (ζ ^ (p * q)) x = x := by
  rw [hζ, TPQ_one]

/-- The `μ_{pq}` action is free off the cusp `(0, c)`. -/
theorem TPQ_eq_self {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) (c ζ : ℂ) {x : SigmaPQ p q c}
    (hx : x.1 ≠ (0, c)) (hfix : TPQ p q c ζ x = x) :
    ζ = 1 := by
  obtain ⟨t, rfl⟩ := phiPQ_surjective hp hq hcop c x
  have ht : t ≠ 0 := fun ht0 ↦ by
    apply hx
    simp [ht0, phiPQ, zero_pow hp.ne', zero_pow hq.ne']
  rw [← phiPQ_equivariant] at hfix
  have hmul : ζ * t = t := phiPQ_injective p hq hcop c hfix
  exact mul_right_cancel₀ ht (by simpa using hmul)

/-- `μ_p` rotational invariance of `K_{p,q,c}`. -/
theorem Kpq_rotate_p {p q : ℕ} (hp : 0 < p) {ζ : ℂ} (hζ : ζ ^ p = 1) (c z : ℂ) :
    ζ * z ∈ GlynnDisks.Kpq p q c ↔ z ∈ GlynnDisks.Kpq p q c := by
  have hdir : ∀ {ω w : ℂ}, ω ^ p = 1 →
      w ∈ GlynnDisks.Kpq p q c → ω * w ∈ GlynnDisks.Kpq p q c := by
    intro ω w hω ⟨u, h0, hb, R, hR⟩
    have hωn : ‖ω‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hp.ne').1 (by rw [← norm_pow, hω, norm_one])
    refine ⟨fun k ↦ if k = 0 then ω * w else u k, by simp, ?_, R, ?_⟩
    · intro k
      cases k with
      | zero => simpa [h0, mul_pow, hω] using hb 0
      | succ k => exact hb (k + 1)
    · intro k
      cases k with
      | zero => simpa [norm_mul, hωn, h0] using hR 0
      | succ k => exact hR (k + 1)
  constructor
  · intro hz
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne'] at hζ; exact zero_ne_one hζ
    have hinv : ζ⁻¹ ^ p = 1 := by rw [inv_pow, hζ, inv_one]
    simpa [inv_mul_cancel_left₀ hζ0] using hdir hinv hz
  · exact hdir hζ

/-- Target `μ_q` sibling symmetry of a single correspondence step. -/
theorem branch_sibling_q (p q : ℕ) {ζ : ℂ} (hζ : ζ ^ q = 1) (c z w : ℂ) :
    ((c + ζ * (w - c)) - c) ^ q = z ^ p ↔ (w - c) ^ q = z ^ p := by
  rw [add_sub_cancel_left, mul_pow, hζ, one_mul]

/-- Parameter `μ_{p-q}` rotational equivariance of `K_{p,q,c}`. -/
theorem Kpq_param_rotate {p q : ℕ} (hpq : q < p) {η : ℂ}
    (hη : η ^ (p - q) = 1) (c z : ℂ) :
    η * z ∈ GlynnDisks.Kpq p q (η * c) ↔ z ∈ GlynnDisks.Kpq p q c := by
  have hpq0 : p - q ≠ 0 := Nat.sub_ne_zero_of_lt hpq
  have hη0 : η ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hpq0] at hη; exact zero_ne_one hη
  have hdir : ∀ {α : ℂ} {c' z' : ℂ}, α ^ (p - q) = 1 →
      z' ∈ GlynnDisks.Kpq p q c' → α * z' ∈ GlynnDisks.Kpq p q (α * c') := by
    intro α c' z' hα ⟨u, h0, hb, R, hR⟩
    have hαn : ‖α‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg α) hpq0).1 (by rw [← norm_pow, hα, norm_one])
    have hαp : α ^ p = α ^ q := by
      calc α ^ p = α ^ (p - q + q) := by rw [Nat.sub_add_cancel hpq.le]
        _ = α ^ (p - q) * α ^ q := pow_add α (p - q) q
        _ = α ^ q := by rw [hα, one_mul]
    refine ⟨fun k ↦ α * u k, by simp [h0], ?_, R, ?_⟩
    · intro k
      calc (α * u (k + 1) - α * c') ^ q = α ^ q * (u (k + 1) - c') ^ q := by
            rw [← mul_sub, mul_pow]
        _ = α ^ p * (u k) ^ p := by rw [hb k, hαp]
        _ = (α * u k) ^ p := (mul_pow _ _ _).symm
    · intro k
      simpa [norm_mul, hαn] using hR k
  constructor
  · intro hz
    have hinv : η⁻¹ ^ (p - q) = 1 := by rw [inv_pow, hη, inv_one]
    simpa [inv_mul_cancel_left₀ hη0] using hdir hinv hz
  · exact hdir hη

/-- Complex conjugation equivariance of `K_{p,q,c}`. -/
theorem Kpq_param_conj (p q : ℕ) (c z : ℂ) :
    star z ∈ GlynnDisks.Kpq p q (star c) ↔ z ∈ GlynnDisks.Kpq p q c := by
  have hdir : ∀ {c' z' : ℂ},
      z' ∈ GlynnDisks.Kpq p q c' → star z' ∈ GlynnDisks.Kpq p q (star c') := by
    intro c' z' ⟨u, h0, hb, R, hR⟩
    refine ⟨fun k ↦ star (u k), by simp [h0], ?_, R, ?_⟩
    · intro k; rw [← star_sub, ← star_pow, hb k, star_pow]
    · intro k; simpa [norm_star] using hR k
  exact ⟨fun hz ↦ by simpa [star_star] using hdir hz, hdir⟩

/-- Class `OO` central symmetry: when `p` and `q` are both odd, `K_{p,q,-c} = -K_{p,q,c}`. -/
theorem Kpq_odd_odd_neg {p q : ℕ} (hpq : q < p) (hp : Odd p) (hq : Odd q) (c z : ℂ) :
    -z ∈ GlynnDisks.Kpq p q (-c) ↔ z ∈ GlynnDisks.Kpq p q c := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hev : Even (p - q) := ⟨a - b, by omega⟩
  simpa using Kpq_param_rotate hpq hev.neg_one_pow c z

/-- Raw parameter symmetry of the `(p,q)` curve: if `η^(p-q) = 1`, then
`(w - c)^q = z^p ↔ (η*w - η*c)^q = (η*z)^p`. -/
theorem curve_parameter_rotate {p q : ℕ} (hpq : q ≤ p) {η c z w : ℂ}
    (hη : η ^ (p - q) = 1) (h : (w - c) ^ q = z ^ p) :
    (η * w - η * c) ^ q = (η * z) ^ p := by
  have hηp : η ^ p = η ^ q := by
    calc η ^ p = η ^ (p - q + q) := by rw [Nat.sub_add_cancel hpq]
      _ = η ^ (p - q) * η ^ q := pow_add η (p - q) q
      _ = η ^ q := by rw [hη, one_mul]
  calc
    (η * w - η * c) ^ q = (η * (w - c)) ^ q := by rw [← mul_sub]
    _ = η ^ q * (w - c) ^ q := mul_pow η (w - c) q
    _ = η ^ q * z ^ p := by rw [h]
    _ = η ^ p * z ^ p := by rw [hηp]
    _ = (η * z) ^ p := (mul_pow η z p).symm

/-- Integer Multibrot parameter symmetry: `z^d + c` is equivariant under
`z ↦ η*z`, `c ↦ η*c` for `η^(d-1) = 1`. -/
theorem multibrot_parameter_rotate {d : ℕ} (hd : 2 ≤ d) {η c z : ℂ}
    (hη : η ^ (d - 1) = 1) :
    (η * z) ^ d + η * c = η * (z ^ d + c) := by
  have hηd : η ^ d = η := by
    calc η ^ d = η ^ ((d - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ = η ^ (d - 1) * η ^ 1 := pow_add η (d - 1) 1
      _ = η := by rw [hη, pow_one, one_mul]
  rw [mul_pow, hηd]
  ring

/-- The critical orbit of the integer Multibrot is rotated by `η`. -/
theorem multibrot_critical_orbit_rotate {d : ℕ} (hd : 2 ≤ d) {η c : ℂ}
    (hη : η ^ (d - 1) = 1) (n : ℕ) :
    η * ((fun z : ℂ => z ^ d + c)^[n] 0) =
      ((fun z : ℂ => z ^ d + η * c)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [← ih]
      exact (multibrot_parameter_rotate hd hη
        (z := (fun z : ℂ => z ^ d + c)^[n] 0)).symm

#print axioms UniformizerPQ.phiPQ_injective
#print axioms UniformizerPQ.phiPQ_surjective
#print axioms UniformizerPQ.phiPQ_bijective
#print axioms UniformizerPQ.phiPQ_equivariant
#print axioms UniformizerPQ.TPQ_mul
#print axioms UniformizerPQ.TPQ_one
#print axioms UniformizerPQ.TPQ_pow_pq
#print axioms UniformizerPQ.TPQ_eq_self
#print axioms UniformizerPQ.Kpq_rotate_p
#print axioms UniformizerPQ.branch_sibling_q
#print axioms UniformizerPQ.Kpq_param_rotate
#print axioms UniformizerPQ.Kpq_param_conj
#print axioms UniformizerPQ.Kpq_odd_odd_neg
#print axioms UniformizerPQ.curve_parameter_rotate
#print axioms UniformizerPQ.multibrot_parameter_rotate
#print axioms UniformizerPQ.multibrot_critical_orbit_rotate

end UniformizerPQ
