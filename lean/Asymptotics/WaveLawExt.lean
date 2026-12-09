import Mathlib
import Asymptotics.WaveLaw
/-!
# Wave-law extensions: the log-coordinate form, the sandwich, and the lift

Companion to `wave-law-extensions.md`.  `WaveLaw.lean` already proves the polar
form, the sheet period, the crest count, and the Glynn member.  This file adds
the §6 targets that were still [paper]:

* **Proposition 1** in the log coordinate, for every real `p`:
  `Z(ℓ) = Re(A exp(p ℓ))` is harmonic; adding `2πiN` multiplies it by
  `exp(2πi pN)`; the exponential is `2πi`-periodic exactly on the integers;
  multiplication by `z = exp ℓ` shifts `p ↦ p + 1`.
* **Lemma 3** (the sandwich): `K^∀ ⊆ K_σ ⊆ K^∃` for every selection.
* **Lemma 5.1**: the normalization `t ↦ (t^q, c + t^m)` of the correspondence
  curve is injective (and surjective) when `gcd(m,q) = 1`.

Theorem 2 (the Green-function asymptotics) is real analysis on
`a_{n+1} = p a_n + δ_n`; it is scoped in the memo, not attempted here.
-/

namespace GlynnWaveExt

open Complex

/-! ## Proposition 1: the wave law in the log coordinate -/

/-- The log-coordinate wave `Z(ℓ) = Re(A exp(p ℓ))`. -/
noncomputable def waveLog (A : ℂ) (p : ℝ) (ℓ : ℂ) : ℝ :=
  (A * Complex.exp ((p : ℂ) * ℓ)).re

/-- **Proposition 1(1), harmonicity.** `Z` is harmonic on the whole `ℓ`-plane:
it is the real part of the entire function `ℓ ↦ A exp(pℓ)`. -/
theorem waveLog_harmonic (A : ℂ) (p : ℝ) (ℓ : ℂ) :
    InnerProductSpace.HarmonicAt (waveLog A p) ℓ := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => (p : ℂ) * z) ℓ :=
    analyticAt_const.mul analyticAt_id
  have hexp : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((p : ℂ) * z)) ℓ := by
    have := hlin.cexp
    simpa [Function.comp_def] using this
  have h : AnalyticAt ℂ (fun z : ℂ => A * Complex.exp ((p : ℂ) * z)) ℓ :=
    analyticAt_const.mul hexp
  exact h.harmonicAt_re

/-- **Proposition 1(2)–(3), deck action.** Adding `2πiN` to `ℓ` multiplies
`exp(pℓ)` by the deck character `exp(2πi pN)`. -/
theorem exp_add_two_pi_I (A : ℂ) (p : ℝ) (ℓ : ℂ) (N : ℤ) :
    A * Complex.exp ((p : ℂ) * (ℓ + 2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I)) =
      A * Complex.exp ((p : ℂ) * ℓ) *
        Complex.exp (2 * (Real.pi : ℂ) * ((p * (N : ℝ)) : ℂ) * Complex.I) := by
  have hsplit : (p : ℂ) * (ℓ + 2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I)
      = (p : ℂ) * ℓ + 2 * (Real.pi : ℂ) * ((p * (N : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]
  ring

/-- **Proposition 1(2), integer periodicity.** `exp(2πi x) = 1` exactly when
`x` is an integer; hence `exp(pℓ)` is `2πiN`-periodic iff `pN ∈ ℤ`. -/
theorem exp_two_pi_mul_I_eq_one_iff (x : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hn' : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      linear_combination hn
    have hx : (x : ℂ) = (n : ℂ) := mul_left_cancel₀ hI hn'
    exact_mod_cast hx
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- **Proposition 1(4), the shift `p ↦ p + 1`.** Multiplication by
`z = exp ℓ` shifts the exponent by one. -/
theorem exp_succ_mul (A : ℂ) (p : ℝ) (ℓ : ℂ) :
    A * Complex.exp (((p + 1 : ℝ) : ℂ) * ℓ) =
      A * Complex.exp ((p : ℂ) * ℓ) * Complex.exp ℓ := by
  have h : (((p + 1 : ℝ) : ℂ) * ℓ) = (p : ℂ) * ℓ + ℓ := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  ring

/-! ## Lemma 3: the selection sandwich -/

/-- A chain of the correspondence `F` from `z`. -/
def IsChain (F : ℂ → Set ℂ) (z : ℂ) (u : ℕ → ℂ) : Prop :=
  u 0 = z ∧ ∀ n, u (n + 1) ∈ F (u n)

/-- A chain is bounded. -/
def ChainBdd (u : ℕ → ℂ) : Prop := ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M

/-- `K^∃`: some chain is bounded. -/
def KExists (F : ℂ → Set ℂ) : Set ℂ :=
  {z | ∃ u, IsChain F z u ∧ ChainBdd u}

/-- `K^∀`: every chain is bounded. -/
def KForall (F : ℂ → Set ℂ) : Set ℂ :=
  {z | ∀ u, IsChain F z u → ChainBdd u}

/-- A selection picks one branch at every point. -/
def IsSelection (F : ℂ → Set ℂ) (σ : ℂ → ℂ) : Prop := ∀ z, σ z ∈ F z

/-- `K_σ`: the `σ`-orbit is bounded. -/
def Ksigma (F : ℂ → Set ℂ) (σ : ℂ → ℂ) : Set ℂ :=
  {z | ∃ M : ℝ, ∀ n, ‖σ^[n] z‖ ≤ M}

/-- The `σ`-orbit is a chain. -/
theorem isChain_iterate {F : ℂ → Set ℂ} {σ : ℂ → ℂ} (hσ : IsSelection F σ) (z : ℂ) :
    IsChain F z (fun n => σ^[n] z) := by
  refine ⟨rfl, ?_⟩
  intro n
  show σ^[n + 1] z ∈ F (σ^[n] z)
  rw [Function.iterate_succ_apply']
  exact hσ _

/-- **Lemma 3, first inclusion.** `K^∀ ⊆ K_σ`. -/
theorem KForall_subset_Ksigma {F : ℂ → Set ℂ} {σ : ℂ → ℂ} (hσ : IsSelection F σ) :
    KForall F ⊆ Ksigma F σ := by
  intro z hz
  exact hz _ (isChain_iterate hσ z)

/-- **Lemma 3, second inclusion.** `K_σ ⊆ K^∃`. -/
theorem Ksigma_subset_KExists {F : ℂ → Set ℂ} {σ : ℂ → ℂ} (hσ : IsSelection F σ) :
    Ksigma F σ ⊆ KExists F := by
  rintro z ⟨M, hM⟩
  exact ⟨fun n => σ^[n] z, isChain_iterate hσ z, M, hM⟩

/-- **Lemma 3, the sandwich.** -/
theorem KForall_subset_KExists {F : ℂ → Set ℂ} {σ : ℂ → ℂ} (hσ : IsSelection F σ) :
    KForall F ⊆ KExists F :=
  (KForall_subset_Ksigma hσ).trans (Ksigma_subset_KExists hσ)

/-! ## Lemma 5.1: the normalization of the correspondence curve -/

/-- The normalization `t ↦ (t^q, c + t^m)` of `(w - c)^q = z^m`. -/
def nu (c : ℂ) (m q : ℕ) (t : ℂ) : ℂ × ℂ := (t ^ q, c + t ^ m)

/-- Every `(t^q, c + t^m)` lies on the curve. -/
theorem nu_mem {c : ℂ} {m q : ℕ} (t : ℂ) :
    ((nu c m q t).2 - c) ^ q = ((nu c m q t).1) ^ m := by
  simp only [nu, add_sub_cancel_left]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- **Lemma 5.1, injectivity.** For coprime `m, q`, `t ↦ (t^q, c + t^m)` is
injective. -/
theorem nu_injective {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (h : Nat.Coprime m q) (c : ℂ) :
    Function.Injective (nu c m q) := by
  intro t t' ht
  simp [nu, Prod.mk.injEq] at ht
  obtain ⟨hq_eq, hm_eq⟩ := ht
  by_cases ht0 : t = 0
  · subst ht0
    have ht' : t' = 0 := by
      have hzero : t' ^ q = 0 := by
        simpa only [zero_pow hq.ne'] using hq_eq.symm
      by_contra hne
      exact (pow_ne_zero q hne) hzero
    exact ht'.symm
  · have ht'0 : t' ≠ 0 := by
      intro h0
      subst h0
      have hzero : t ^ q = 0 := by
        simpa only [zero_pow hq.ne'] using hq_eq
      exact ht0 (by_contra fun hne => (pow_ne_zero q hne) hzero)
    set ζ : ℂ := t' / t with hζ
    have hζq : ζ ^ q = 1 := by
      rw [hζ, div_pow, hq_eq]
      exact div_self (pow_ne_zero q ht'0)
    have hζm : ζ ^ m = 1 := by
      rw [hζ, div_pow, hm_eq]
      exact div_self (pow_ne_zero m ht'0)
    have hζ1 : ζ = 1 := by
      have hm' : orderOf ζ ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hζm
      have hq' : orderOf ζ ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hζq
      have h1 : orderOf ζ ∣ Nat.gcd m q := Nat.dvd_gcd hm' hq'
      rw [h.gcd_eq_one] at h1
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    have h2 : t' = t := by
      have h3 : t' / t = 1 := by rw [← hζ]; exact hζ1
      exact (div_eq_one_iff_eq ht0).mp h3
    exact h2.symm

open Polynomial in
/-- Every complex number has a `q`-th root. -/
theorem exists_pow_eq_complex {q : ℕ} (hq : 0 < q) (z : ℂ) : ∃ t : ℂ, t ^ q = z := by
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, zero_pow hq.ne']⟩
  · let P : ℂ[X] := X ^ q - C z
    have hdeg : P.degree = (q : WithBot ℕ) := by
      simpa [P] using Polynomial.degree_X_pow_sub_C hq z
    have hpos : 0 < P.degree := by
      rw [hdeg]
      exact_mod_cast hq
    obtain ⟨t, ht⟩ := Complex.exists_root hpos
    refine ⟨t, ?_⟩
    have ht' : t ^ q - z = 0 := by simpa [P] using ht
    exact sub_eq_zero.mp ht'

/-- On the `q`-th roots of unity, `ζ ↦ ζ^m` is surjective when `m, q` are
coprime: `ζ = η^a` with `a m + b q = 1`. -/
theorem exists_pow_eq_of_pow_eq_one {m q : ℕ} {η : ℂ} (hq : 0 < q) (hη : η ^ q = 1)
    (h : Nat.Coprime m q) : ∃ ζ : ℂ, ζ ^ q = 1 ∧ ζ ^ m = η := by
  obtain ⟨a, b, hab⟩ := h.isCoprime
  have hη0 : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne'] at hη
    exact zero_ne_one hη
  refine ⟨η ^ a, ?_, ?_⟩
  · calc (η ^ a) ^ q = η ^ (a * (q : ℤ)) := by rw [← zpow_natCast, zpow_mul]
      _ = η ^ ((q : ℤ) * a) := by rw [mul_comm]
      _ = (η ^ q) ^ a := zpow_mul η (q : ℤ) a
      _ = 1 := by rw [hη, one_zpow]
  · calc (η ^ a) ^ m = η ^ (a * (m : ℤ)) := by rw [← zpow_natCast, zpow_mul]
      _ = η ^ (1 - b * (q : ℤ)) := by
          congr 1
          omega
      _ = η ^ (1 + -(b * (q : ℤ))) := by ring_nf
      _ = η ^ (1 : ℤ) * η ^ (-(b * (q : ℤ))) := zpow_add₀ hη0 1 (-(b * (q : ℤ)))
      _ = η * (η ^ (b * (q : ℤ)))⁻¹ := by rw [zpow_one, zpow_neg]
      _ = η * ((η ^ q) ^ b)⁻¹ := by
          rw [show b * (q : ℤ) = (q : ℤ) * b by ring, zpow_mul, zpow_natCast]
      _ = η * (1 ^ b)⁻¹ := by rw [hη]
      _ = η := by simp

/-- **Lemma 5.1, surjectivity.** For coprime `m, q`, every point of the curve
`(w - c)^q = z^m` is `(t^q, c + t^m)` for some `t`. -/
theorem nu_surjective {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (h : Nat.Coprime m q) (c : ℂ) :
    ∀ p : ℂ × ℂ, (p.2 - c) ^ q = p.1 ^ m → ∃ t, nu c m q t = p := by
  rintro ⟨z, w⟩ hmem
  by_cases hz : z = 0
  · have hw : w = c := by
      have hzero : (w - c) ^ q = 0 := by
        rw [hmem, hz, zero_pow hm.ne']
      by_contra hne
      exact (pow_ne_zero q (sub_ne_zero.mpr hne)) hzero
    refine ⟨0, ?_⟩
    simp only [nu, hz, hw, zero_pow hq.ne', zero_pow hm.ne']
    exact Prod.ext rfl (by ring)
  · have hzpow : z ^ m ≠ 0 := pow_ne_zero m hz
    have hwc : w - c ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne'] at hmem
      exact hzpow hmem.symm
    obtain ⟨t0, ht0⟩ := exists_pow_eq_complex hq z
    have ht0ne : t0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne'] at ht0
      exact hz ht0.symm
    have hηq : ((w - c) / t0 ^ m) ^ q = 1 := by
      rw [div_pow, hmem, ← ht0]
      have h1 : (t0 ^ q) ^ m = (t0 ^ m) ^ q := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [h1, div_self]
      exact pow_ne_zero q (pow_ne_zero m ht0ne)
    obtain ⟨ζ, hζq, hζm⟩ := exists_pow_eq_of_pow_eq_one hq hηq h
    refine ⟨ζ * t0, ?_⟩
    have htq : (ζ * t0) ^ q = z := by rw [mul_pow, hζq, one_mul, ht0]
    have htm : (ζ * t0) ^ m = w - c := by
      rw [mul_pow, hζm]
      exact div_mul_cancel₀ (w - c) (pow_ne_zero m ht0ne)
    simp only [nu, htq, htm]
    exact Prod.ext rfl (by ring)

/-! ## Theorem 2, the sequence core

The full Theorem 2 needs the complex log bound and the specific constants
`R_0`, `C`.  The two real-analysis facts it rests on are isolated here:
the escape-step arithmetic and the absolute convergence of the Green series.
-/

/-- **Theorem 2, Step 1 arithmetic.** If `L ≤ (p-1)/2 · a` and `p > 1`, then
`p a - L ≥ (p+1)/2 · a > a`. -/
theorem escape_step_arith {p a L : ℝ} (hp : 1 < p) (hL : L ≤ (p - 1) / 2 * a) :
    (p + 1) / 2 * a ≤ p * a - L := by
  linarith

/-- **Theorem 2, Step 2 summability.** The Green series
`Σ p^{-(n+1)} δ_n` converges absolutely whenever `|δ_n|` is bounded and
`p > 1`. -/
theorem summable_green_series {δ : ℕ → ℝ} {p : ℝ} (hp : 1 < p) {C : ℝ}
    (hδ : ∀ n, |δ n| ≤ C) :
    Summable (fun n : ℕ => (1 / p) ^ (n + 1) * δ n) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 ≤ 1 / p := by positivity
  have hr1 : 1 / p < 1 := by
    rw [div_lt_one hp0]
    linarith
  have hgeom : Summable (fun n : ℕ => C * (1 / p) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hg : Summable (fun n : ℕ => C * (1 / p) ^ (n + 1)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => C * (1 / p) ^ n) 1).mpr hgeom
    simpa using h
  refine Summable.of_norm_bounded hg ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
  calc (1 / p) ^ (n + 1) * |δ n| ≤ (1 / p) ^ (n + 1) * C :=
        mul_le_mul_of_nonneg_left (hδ n) (by positivity)
    _ = C * (1 / p) ^ (n + 1) := mul_comm _ _

#print axioms GlynnWaveExt.waveLog_harmonic
#print axioms GlynnWaveExt.exp_add_two_pi_I
#print axioms GlynnWaveExt.exp_two_pi_mul_I_eq_one_iff
#print axioms GlynnWaveExt.exp_succ_mul
#print axioms GlynnWaveExt.KForall_subset_Ksigma
#print axioms GlynnWaveExt.Ksigma_subset_KExists
#print axioms GlynnWaveExt.KForall_subset_KExists
#print axioms GlynnWaveExt.isChain_iterate
#print axioms GlynnWaveExt.nu_mem
#print axioms GlynnWaveExt.nu_injective
#print axioms GlynnWaveExt.nu_surjective
#print axioms GlynnWaveExt.exists_pow_eq_complex
#print axioms GlynnWaveExt.exists_pow_eq_of_pow_eq_one
#print axioms GlynnWaveExt.escape_step_arith
#print axioms GlynnWaveExt.summable_green_series

end GlynnWaveExt
