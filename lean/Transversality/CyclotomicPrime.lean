import Mathlib
import Transversality.CyclotomicNorm
import Transversality.NormValuation


/-!
# The cyclotomic-prime lemma

For a number field `F = ℚ(ζ_d)` and a primitive `d`-th root `η`, the lemma
produces a prime `v` over a rational prime `ρ ∣ p` at which
`idealVal v (η - 1) < idealVal v p`.

The file contains:

* `primesOverNat_eq_singleton_of_ncard`: the unique-prime bridge;
* `cyclotomic_prime_power_valuation_of_norm`: the prime-power case with the
  norm supplied as a hypothesis;
* `cyclotomic_prime_power_valuation`: the odd prime-power case;
* `cyclotomic_prime_power_valuation_two`: the `2`-power case, `d ≥ 4`;
* `cyclotomic_prime_valuation`: the full lemma for every `d ∣ p`, `p > 2`.
-/

namespace Transversality

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- If there is a unique prime over `(ℓ)`, then `primesOverNat F ℓ` is a
singleton. -/
theorem primesOverNat_eq_singleton_of_ncard
    {ℓ : ℕ} (h : (Ideal.primesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)).ncard = 1)
    {v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv₀ : v₀ ∈ NumberField.primesOverNat F ℓ) :
    NumberField.primesOverNat F ℓ = {v₀} := by
  obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp h
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hv₀, ?_⟩
  intro v hv
  have hvP : v.asIdeal ∈ Ideal.primesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F) :=
    ⟨v.isPrime, NumberField.mem_primesOverNat_iff.mp hv⟩
  have hv₀P : v₀.asIdeal ∈ Ideal.primesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F) :=
    ⟨v₀.isPrime, NumberField.mem_primesOverNat_iff.mp hv₀⟩
  rw [hP₀] at hvP hv₀P
  rw [Set.mem_singleton_iff] at hvP hv₀P
  exact IsDedekindDomain.HeightOneSpectrum.ext (hvP.trans hv₀P.symm)

/-- `idealVal` is insensitive to the sign of its argument. -/
theorem idealVal_neg (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    NumberField.idealVal v (-x) = NumberField.idealVal v x := by
  rw [NumberField.idealVal_def, NumberField.idealVal_def, Ideal.span_singleton_neg]

/-- A prime `v` lying over `(ℓ)` has positive valuation at `ℓ`. -/
theorem idealVal_natCast_pos_of_mem {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ NumberField.primesOverNat F ℓ) :
    0 < NumberField.idealVal v (ℓ : 𝓞 F) := by
  rw [NumberField.idealVal_natCast_eq_ramificationIdxNat v ℓ]
  exact NumberField.ramificationIdxNat_pos hv

/-- A prime `v` not lying over `(ℓ)` has zero valuation at `ℓ`. -/
theorem idealVal_natCast_eq_zero_of_notMem {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ NumberField.primesOverNat F ℓ) :
    NumberField.idealVal v (ℓ : 𝓞 F) = 0 := by
  rw [NumberField.idealVal_natCast_eq_ramificationIdxNat v ℓ,
    NumberField.ramificationIdxNat_of_notMem hv]

/-- If the `ℓ`-adic valuation of the norm of `x` vanishes, then `idealVal v x`
vanishes at every prime `v` over `ℓ`. -/
theorem idealVal_eq_zero_of_padicValNat_norm_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ NumberField.primesOverNat F ℓ) {x : 𝓞 F} (hx : x ≠ 0)
    (h : padicValNat ℓ (Algebra.norm ℤ x).natAbs = 0) :
    NumberField.idealVal v x = 0 := by
  have hsum := NumberField.padicValNat_natAbs_norm_eq_sum_inertiaDegNat (F := F) ℓ hx
  rw [h] at hsum
  have hsingle : NumberField.idealVal v x * NumberField.inertiaDegNat F ℓ v ≤
      ∑ w ∈ NumberField.primesOverNat F ℓ,
        NumberField.idealVal w x * NumberField.inertiaDegNat F ℓ w :=
    Finset.single_le_sum
      (f := fun w ↦ NumberField.idealVal w x * NumberField.inertiaDegNat F ℓ w)
      (fun _ _ ↦ Nat.zero_le _) hv
  rw [← hsum] at hsingle
  have hprod : NumberField.idealVal v x * NumberField.inertiaDegNat F ℓ v = 0 := by omega
  have hf : NumberField.inertiaDegNat F ℓ v ≠ 0 :=
    (NumberField.inertiaDegNat_pos hv).ne'
  exact (Nat.mul_eq_zero.mp hprod).resolve_right hf

/-- A nonzero `x` with positive `idealVal` at `v` generates an ideal divisible
by `v.asIdeal`. -/
theorem asIdeal_dvd_span_of_idealVal_pos (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (h : 0 < NumberField.idealVal v x) :
    v.asIdeal ∣ Ideal.span ({x} : Set (𝓞 F)) := by
  simpa using (NumberField.pow_dvd_span_iff_le_idealVal v hx 1).mpr
    (by omega : 1 ≤ NumberField.idealVal v x)

/-- **Prime-power cyclotomic-prime lemma**, with the norm supplied as a
hypothesis.  If `F = ℚ(ζ_{p^{k+1}})`, `p^{k+1} > 2`, and
`N(η - 1) = p`, then the unique prime over `p` satisfies
`idealVal (η - 1) = 1 < p^k (p - 1) = idealVal p`. -/
theorem cyclotomic_prime_power_valuation_of_norm
    (p k : ℕ) [Fact p.Prime] (hd2 : 2 < p ^ (k + 1))
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ F]
    {ζ η : F} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (hnorm : Algebra.norm ℤ (hη.toInteger - 1) = (p : ℤ)) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      NumberField.idealVal v (hη.toInteger - 1) <
        NumberField.idealVal v (p : 𝓞 F) := by
  classical
  let P : Ideal (𝓞 F) := Ideal.span {hζ.toInteger - 1}
  have hPprime : P.IsPrime :=
    IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p k hζ
  have hP_dvd : P ∣ Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    have hdiv : hζ.toInteger - 1 ∣ ((p : ℤ) : 𝓞 F) :=
      (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff p k hζ).mpr
        (dvd_refl (p : ℤ))
    simpa using hdiv
  have hspan_ne : (Ideal.span ({(p : ℤ)} : Set ℤ)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hPlies : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    rw [Ideal.liesOver_iff_dvd_map hPprime.ne_top]
    rw [Ideal.map_span, Set.image_singleton]
    simpa using hP_dvd
  have hPne : P ≠ ⊥ := by
    intro hbot
    have : (Ideal.span ({(p : ℤ)} : Set ℤ)) = ⊥ := by
      rw [hPlies.over, hbot, Ideal.under_bot]
    exact hspan_ne this
  let v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hPprime, hPne⟩
  have hv₀ : v₀ ∈ NumberField.primesOverNat F p :=
    NumberField.mem_primesOverNat_iff.mpr (by simpa [v₀] using hPlies)
  have huniq : NumberField.primesOverNat F p = {v₀} :=
    primesOverNat_eq_singleton_of_ncard
      (by simpa using IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow p k F) hv₀
  have hchoose_eq :
      ∀ h : ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧
        Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)),
        h.choose = v₀.asIdeal := by
    intro h
    let Q := h.choose
    have hQprime : Q.IsPrime := h.choose_spec.1
    have hQlies : Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := h.choose_spec.2
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have : (Ideal.span ({(p : ℤ)} : Set ℤ)) = ⊥ := by
        rw [hQlies.over, hbot, Ideal.under_bot]
      exact hspan_ne this
    let vQ : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨Q, hQprime, hQne⟩
    have hvQ : vQ ∈ NumberField.primesOverNat F p :=
      NumberField.mem_primesOverNat_iff.mpr hQlies
    rw [huniq] at hvQ
    have hveq : vQ = v₀ := by simpa using hvQ
    have := congrArg (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦ v.asIdeal) hveq
    simpa [vQ] using this
  have hramIn : (Ideal.span ({(p : ℤ)} : Set ℤ)).ramificationIdxIn (𝓞 F) =
      v₀.asIdeal.ramificationIdx ℤ := by
    unfold Ideal.ramificationIdxIn
    split_ifs with h
    · rw [hchoose_eq h]
    · exact absurd ⟨v₀.asIdeal, v₀.isPrime, hPlies⟩ h
  have hram : NumberField.ramificationIdxNat F p v₀ = p ^ k * (p - 1) := by
    rw [NumberField.ramificationIdxNat_eq_ramificationIdx']
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (Ideal.span ({(p : ℤ)} : Set ℤ)) v₀.asIdeal hspan_ne]
    rw [← hramIn]
    simpa using IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow p k F
  have hfIn : (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 F) =
      v₀.asIdeal.inertiaDeg ℤ := by
    unfold Ideal.inertiaDegIn
    split_ifs with h
    · rw [hchoose_eq h]
    · exact absurd ⟨v₀.asIdeal, v₀.isPrime, hPlies⟩ h
  have hf : NumberField.inertiaDegNat F p v₀ = 1 := by
    rw [NumberField.inertiaDegNat_of_mem hv₀]
    rw [← hfIn]
    simpa using IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime_pow p k F
  have hx : hη.toInteger - 1 ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hnorm.symm)
  have hpad : padicValNat p (Algebra.norm ℤ (hη.toInteger - 1)).natAbs = 1 := by
    rw [hnorm, Int.natAbs_natCast]
    simp
  have hnormval := NumberField.padicValNat_natAbs_norm_eq_of_unique_prime
    (ℓ := p) huniq hx
  rw [hpad, hf, mul_one] at hnormval
  have hid : NumberField.idealVal v₀ (hη.toInteger - 1) = 1 := hnormval.symm
  have hpval : NumberField.idealVal v₀ (p : 𝓞 F) =
      NumberField.ramificationIdxNat F p v₀ :=
    NumberField.idealVal_natCast_eq_ramificationIdxNat v₀ p
  refine ⟨v₀, ?_⟩
  rw [hid, hpval, hram]
  have hbig : 1 < p ^ k * (p - 1) := by
    rcases eq_or_ne p 2 with rfl | hpne
    · have hk1 : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        subst hk0
        norm_num at hd2
      have h2k : 1 < 2 ^ k := by
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      simpa using h2k
    · have hp3 : 2 < p := by
        have := (Fact.out : p.Prime).two_le
        omega
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
      have h2 : 2 ≤ p - 1 := by omega
      calc 1 < 2 := by norm_num
        _ ≤ p ^ k * (p - 1) := Nat.mul_le_mul h1 h2
  exact hbig

/-- **Cyclotomic-prime lemma, odd prime-power case.** For an odd prime `p`
and `F = ℚ(ζ_{p^{k+1}})`, the unique prime over `p` separates `η - 1` from
`p`: `idealVal (η - 1) = 1 < φ(p^{k+1}) = idealVal p`. -/
theorem cyclotomic_prime_power_valuation
    (p k : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ F]
    {ζ η : F} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      NumberField.idealVal v (hη.toInteger - 1) <
        NumberField.idealVal v (p : 𝓞 F) := by
  have hd2 : 2 < p ^ (k + 1) := by
    have hple : p ≤ p ^ (k + 1) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) :=
          Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    omega
  exact cyclotomic_prime_power_valuation_of_norm p k hd2 hζ hη
    (hη.norm_toInteger_sub_one_of_prime_ne_two (by omega))

/-- **Cyclotomic-prime lemma, `2`-power case.** For `k ≥ 1` and
`F = ℚ(ζ_{2^{k+1}})`, the unique prime over `2` separates `η - 1` from `2`:
`idealVal (η - 1) = 1 < 2^k = idealVal 2`. -/
theorem cyclotomic_prime_power_valuation_two
    (k : ℕ) (hk : 1 ≤ k)
    [IsCyclotomicExtension {2 ^ (k + 1)} ℚ F]
    {ζ η : F} (hζ : IsPrimitiveRoot ζ (2 ^ (k + 1)))
    (hη : IsPrimitiveRoot η (2 ^ (k + 1))) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      NumberField.idealVal v (hη.toInteger - 1) <
        NumberField.idealVal v (2 : 𝓞 F) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hd2 : 2 < 2 ^ (k' + 1 + 1) := by
    have h2 : 1 < 2 ^ (k' + 1) :=
      Nat.one_lt_pow (by omega) (by norm_num)
    omega
  refine cyclotomic_prime_power_valuation_of_norm 2 (k' + 1) hd2 hζ hη ?_
  simpa using
    (IsPrimitiveRoot.norm_toInteger_sub_one_of_eq_two_pow (k := k') (ζ := η) hη)

/-- **The full cyclotomic-prime lemma.** Let `p > 2`, `d > 1`, `d ∣ p`, and
let `F = ℚ(ζ_d)` with `η` a primitive `d`-th root of unity.  Then some prime
`v` of `𝓞 F` over a rational prime dividing `p` satisfies
`idealVal v (η - 1) < idealVal v p`. -/
theorem cyclotomic_prime_valuation
    (p d : ℕ) [NeZero d] (hp : 2 < p) (hd : 1 < d) (hdp : d ∣ p)
    [IsCyclotomicExtension {d} ℚ F]
    {η : F} (hη : IsPrimitiveRoot η d) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) ∧
        NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 F) := by
  classical
  have hp_ne : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases eq_or_lt_of_le (show 2 ≤ d by omega) with rfl | hd2
  · -- `d = 2`
    have hηneg : η = -1 := hη.eq_neg_one_of_two_right
    have htoInt : hη.toInteger = -1 := by
      apply Subtype.ext
      rw [IsPrimitiveRoot.coe_toInteger, hηneg]
      rfl
    have hsub : hη.toInteger - 1 = -(2 : 𝓞 F) := by
      rw [htoInt]
      ring
    by_cases h4 : 4 ∣ p
    · -- `4 ∣ p`: the prime over `2` works.
      obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat F 2
      have hval2 : 0 < NumberField.idealVal v (2 : 𝓞 F) :=
        idealVal_natCast_pos_of_mem hv
      have heta : NumberField.idealVal v (hη.toInteger - 1) =
          NumberField.idealVal v (2 : 𝓞 F) := by
        rw [hsub, idealVal_neg]
      have hp4 : p = 4 * (p / 4) := (Nat.mul_div_cancel' h4).symm
      have h4ne : (4 : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
      have hqne : ((p / 4 : ℕ) : 𝓞 F) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) h4) (by norm_num)).ne'
      have hvalp : NumberField.idealVal v (p : 𝓞 F) =
          NumberField.idealVal v (4 : 𝓞 F) +
            NumberField.idealVal v ((p / 4 : ℕ) : 𝓞 F) := by
        rw [show (p : 𝓞 F) = ((4 * (p / 4) : ℕ) : 𝓞 F) from congrArg (fun n : ℕ ↦ (n : 𝓞 F)) hp4]
        rw [Nat.cast_mul, Nat.cast_ofNat, NumberField.idealVal_mul v h4ne hqne]
      have hval4 : NumberField.idealVal v (4 : 𝓞 F) =
          2 * NumberField.idealVal v (2 : 𝓞 F) := by
        have h : (4 : 𝓞 F) = (2 : 𝓞 F) ^ 2 := by norm_num
        rw [h, NumberField.idealVal_pow]
      have hlt : NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 F) := by
        rw [heta, hvalp, hval4]
        omega
      have hpos : 0 < NumberField.idealVal v (p : 𝓞 F) := by
        rw [hvalp, hval4]
        omega
      exact ⟨v, asIdeal_dvd_span_of_idealVal_pos v hp_ne hpos, hlt⟩
    · -- `¬ 4 ∣ p`: an odd prime factor of `p` works.
      have h2dvd : 2 ∣ p := hdp
      have hp2 : p = 2 * (p / 2) := (Nat.mul_div_cancel' h2dvd).symm
      have hm_odd : ¬ 2 ∣ p / 2 := by
        intro h
        obtain ⟨c, hc⟩ := h
        apply h4
        refine ⟨c, ?_⟩
        calc p = 2 * (p / 2) := hp2
          _ = 2 * (2 * c) := by rw [hc]
          _ = 4 * c := by ring
      have hm_ne_one : p / 2 ≠ 1 := by
        intro h
        rw [h] at hp2
        omega
      obtain ⟨ρ, hρprime, hρdvd⟩ := Nat.exists_prime_and_dvd hm_ne_one
      have : Fact ρ.Prime := ⟨hρprime⟩
      have hρne2 : ρ ≠ 2 := by
        intro h
        exact hm_odd (h ▸ hρdvd)
      obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat F ρ
      have hv2 : v ∉ NumberField.primesOverNat F 2 := by
        intro hv2
        have hlies2 : v.asIdeal.LiesOver (Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
          NumberField.mem_primesOverNat_iff.mp hv2
        have hliesρ : v.asIdeal.LiesOver (Ideal.span ({(ρ : ℤ)} : Set ℤ)) :=
          NumberField.mem_primesOverNat_iff.mp hv
        have heq : (Ideal.span ({(2 : ℤ)} : Set ℤ)) =
            (Ideal.span ({(ρ : ℤ)} : Set ℤ)) := by
          rw [hlies2.over, ← hliesρ.over]
        have h2dvdρ : 2 ∣ ρ := by
          have hmem : (ρ : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := by
            rw [heq]
            exact Ideal.mem_span_singleton.mpr (dvd_refl (ρ : ℤ))
          rw [Ideal.mem_span_singleton] at hmem
          exact_mod_cast hmem
        have hρeq2 : ρ = 2 := (Nat.Prime.dvd_iff_eq hρprime (by norm_num)).mp h2dvdρ
        exact hρne2 hρeq2
      have hval2zero : NumberField.idealVal v (2 : 𝓞 F) = 0 :=
        idealVal_natCast_eq_zero_of_notMem hv2
      have heta : NumberField.idealVal v (hη.toInteger - 1) = 0 := by
        rw [hsub, idealVal_neg, hval2zero]
      have hhalf : p / 2 ∣ p := by
        refine ⟨2, ?_⟩
        calc p = 2 * (p / 2) := hp2
          _ = (p / 2) * 2 := by ring
      have hρdvd_p : ρ ∣ p := hρdvd.trans hhalf
      have hpρ : p = ρ * (p / ρ) := (Nat.mul_div_cancel' hρdvd_p).symm
      have hqne : ((p / ρ : ℕ) : 𝓞 F) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) hρdvd_p) hρprime.pos).ne'
      have hvalp : 0 < NumberField.idealVal v (p : 𝓞 F) := by
        rw [show (p : 𝓞 F) = ((ρ * (p / ρ) : ℕ) : 𝓞 F) from congrArg (fun n : ℕ ↦ (n : 𝓞 F)) hpρ]
        rw [Nat.cast_mul,
          NumberField.idealVal_mul v (Nat.cast_ne_zero.mpr hρprime.ne_zero) hqne]
        have hpos : 0 < NumberField.idealVal v (ρ : 𝓞 F) :=
          idealVal_natCast_pos_of_mem hv
        omega
      exact ⟨v, asIdeal_dvd_span_of_idealVal_pos v hp_ne hvalp, by omega⟩
  · -- `d > 2`
    by_cases hpp : ∃ ρ : ℕ, ρ.Prime ∧ ∃ j : ℕ, d = ρ ^ j
    · -- `d` is a prime power
      obtain ⟨ρ, hρprime, j, rfl⟩ := hpp
      have : Fact ρ.Prime := ⟨hρprime⟩
      have hj : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj
        · subst hj0
          simp at hd2
        · exact hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hρdvd : ρ ∣ p :=
        (dvd_pow_self ρ (by omega : k + 1 ≠ 0)).trans hdp
      have hnorm : Algebra.norm ℤ (hη.toInteger - 1) = (ρ : ℤ) := by
        rcases eq_or_ne ρ 2 with rfl | hρne2
        · have hk1 : 1 ≤ k := by
            by_contra h
            have hk0 : k = 0 := by omega
            subst hk0
            norm_num at hd2
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using
            (IsPrimitiveRoot.norm_toInteger_sub_one_of_eq_two_pow (k := k') (ζ := η) hη)
        · exact hη.norm_toInteger_sub_one_of_prime_ne_two hρne2
      obtain ⟨v, hv_lt⟩ :=
        cyclotomic_prime_power_valuation_of_norm ρ k hd2 hη hη hnorm
      have hpρ : p = ρ * (p / ρ) := (Nat.mul_div_cancel' hρdvd).symm
      have hqne : ((p / ρ : ℕ) : 𝓞 F) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) hρdvd) hρprime.pos).ne'
      have hvalp_eq : NumberField.idealVal v (p : 𝓞 F) =
          NumberField.idealVal v (ρ : 𝓞 F) +
            NumberField.idealVal v ((p / ρ : ℕ) : 𝓞 F) := by
        rw [show (p : 𝓞 F) = ((ρ * (p / ρ) : ℕ) : 𝓞 F) from congrArg (fun n : ℕ ↦ (n : 𝓞 F)) hpρ]
        rw [Nat.cast_mul,
          NumberField.idealVal_mul v (Nat.cast_ne_zero.mpr hρprime.ne_zero) hqne]
      have hle : NumberField.idealVal v (ρ : 𝓞 F) ≤
          NumberField.idealVal v (p : 𝓞 F) := by
        rw [hvalp_eq]
        omega
      have hlt : NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 F) := lt_of_lt_of_le hv_lt hle
      have hρpos : 0 < NumberField.idealVal v (ρ : 𝓞 F) := by omega
      have hpos : 0 < NumberField.idealVal v (p : 𝓞 F) :=
        lt_of_lt_of_le hρpos hle
      exact ⟨v, asIdeal_dvd_span_of_idealVal_pos v hp_ne hpos, hlt⟩
    · -- `d` is not a prime power: `η - 1` is a unit at every prime.
      have hnotpp : ∀ {ρ : ℕ}, Nat.Prime ρ → ∀ j : ℕ, ρ ^ j ≠ d := by
        intro ρ hρ j hj
        exact hpp ⟨ρ, hρ, j, hj.symm⟩
      have hnorm1 : Algebra.norm ℤ (hη.toInteger - 1) = 1 :=
        hη.norm_toInteger_sub_one_eq_one hd2 hnotpp
      obtain ⟨ρ, hρprime, hρdvd⟩ := Nat.exists_prime_and_dvd (by omega : p ≠ 1)
      have : Fact ρ.Prime := ⟨hρprime⟩
      obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat F ρ
      have hx : hη.toInteger - 1 ≠ 0 := by
        intro h0
        rw [h0, Algebra.norm_zero] at hnorm1
        norm_num at hnorm1
      have hpad0 : padicValNat ρ (Algebra.norm ℤ (hη.toInteger - 1)).natAbs = 0 := by
        rw [hnorm1, Int.natAbs_one]
        exact padicValNat_one_right ρ
      have hval0 : NumberField.idealVal v (hη.toInteger - 1) = 0 :=
        idealVal_eq_zero_of_padicValNat_norm_eq_zero hv hx hpad0
      have hpρ : p = ρ * (p / ρ) := (Nat.mul_div_cancel' hρdvd).symm
      have hqne : ((p / ρ : ℕ) : 𝓞 F) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) hρdvd) hρprime.pos).ne'
      have hvalp : 0 < NumberField.idealVal v (p : 𝓞 F) := by
        rw [show (p : 𝓞 F) = ((ρ * (p / ρ) : ℕ) : 𝓞 F) from congrArg (fun n : ℕ ↦ (n : 𝓞 F)) hpρ]
        rw [Nat.cast_mul,
          NumberField.idealVal_mul v (Nat.cast_ne_zero.mpr hρprime.ne_zero) hqne]
        have hpos : 0 < NumberField.idealVal v (ρ : 𝓞 F) :=
          idealVal_natCast_pos_of_mem hv
        omega
      exact ⟨v, asIdeal_dvd_span_of_idealVal_pos v hp_ne hvalp, by omega⟩

end Transversality
