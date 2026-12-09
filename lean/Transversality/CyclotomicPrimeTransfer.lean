import Mathlib
import Transversality.CyclotomicPrime
import Transversality.NormValuation


/-!
# Transfer of ideal valuations along an extension of number fields

If `L ⊆ K` are number fields, `w` is a height-one prime of `𝓞 L`, and `v` is a
height-one prime of `𝓞 K` lying over `w`, then for every nonzero `x : 𝓞 L`

`idealVal v (algebraMap (𝓞 L) (𝓞 K) x) = e(v/w) * idealVal w x`,

where `e(v/w) = w.asIdeal.ramificationIdx' v.asIdeal`.  Consequently the strict
inequality `idealVal w (η - 1) < idealVal w p` transfers to `v`.

The proof is the base-change identity for `emultiplicity`:
`Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul`, converted to
`normalizedFactors.count` with
`UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors`.
-/

open NumberField UniqueFactorizationMonoid

namespace Transversality

/-! ## Abstract Dedekind-domain core -/

section Abstract

variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S] [Algebra R S] [FaithfulSMul R S]

/-- The multiplicity of a height-one prime in the factorization of `(x)`,
written out so that the base-change computation is independent of the
`NumberField` API. -/
noncomputable def idealValOfSpan (v : IsDedekindDomain.HeightOneSpectrum S) (x : S) : ℕ :=
  (normalizedFactors (Ideal.span ({x} : Set S))).count v.asIdeal

@[simp]
theorem idealValOfSpan_zero (v : IsDedekindDomain.HeightOneSpectrum S) :
    idealValOfSpan v 0 = 0 := by
  rw [idealValOfSpan, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot,
    UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.count_zero]

/-- **Base change of the ideal valuation.**  If `v` lies over `w`, then
`v(algebraMap x) = e(v/w) * w(x)` for every nonzero `x`.  Note the argument
order of `ramificationIdx'`: the index of `v` over `w` is
`w.asIdeal.ramificationIdx' v.asIdeal`. -/
theorem idealValOfSpan_algebraMap
    (w : IsDedekindDomain.HeightOneSpectrum R)
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver w.asIdeal]
    {x : R} (hx : x ≠ 0) :
    idealValOfSpan v (algebraMap R S x) =
      (w.asIdeal.ramificationIdx' v.asIdeal) * idealValOfSpan w x := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hx' : algebraMap R S x ≠ 0 := fun h => hx (hinj (by simpa using h))
  have hspan : Ideal.span ({x} : Set R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hx
  have hmap_ne : ((Ideal.span ({x} : Set R)).map (algebraMap R S)) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hx'
  have hmap : Ideal.span ({algebraMap R S x} : Set S)
      = (Ideal.span ({x} : Set R)).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hv_irr : Irreducible v.asIdeal :=
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  have hw_irr : Irreducible w.asIdeal :=
    (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible
  have hE := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (R := R) (S := S) (v := w.asIdeal) (w := v.asIdeal)
    (I := Ideal.span ({x} : Set R)) hspan hw_irr hv_irr v.ne_bot
  have h1 : emultiplicity v.asIdeal ((Ideal.span ({x} : Set R)).map (algebraMap R S))
      = (((normalizedFactors ((Ideal.span ({x} : Set R)).map (algebraMap R S))).count
          v.asIdeal : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_count_normalizedFactors hv_irr hmap_ne]
    simp
  have h2 : emultiplicity w.asIdeal (Ideal.span ({x} : Set R))
      = (((normalizedFactors (Ideal.span ({x} : Set R))).count w.asIdeal : ℕ) : ℕ∞) := by
    rw [emultiplicity_eq_count_normalizedFactors hw_irr hspan]
    simp
  rw [h1, h2, ← Nat.cast_mul] at hE
  have hcount := Nat.cast_injective hE
  simpa [idealValOfSpan, hmap] using hcount

end Abstract

end Transversality

namespace NumberField

section NumberField

variable {L K : Type*} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]

/-- `NumberField.idealVal` is the abstract multiplicity. -/
theorem idealVal_eq_idealValOfSpan (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (x : 𝓞 L) :
    NumberField.idealVal v x = Transversality.idealValOfSpan v x := rfl

/-- **Base change of `idealVal`.** -/
theorem idealVal_algebraMap
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver w.asIdeal]
    {x : 𝓞 L} (hx : x ≠ 0) :
    NumberField.idealVal v (algebraMap (𝓞 L) (𝓞 K) x) =
      (w.asIdeal.ramificationIdx' v.asIdeal) * NumberField.idealVal w x := by
  have := Transversality.idealValOfSpan_algebraMap (R := 𝓞 L) (S := 𝓞 K) w v hx
  simpa [idealVal_eq_idealValOfSpan] using this

/-- The same identity, phrased with `Ideal.ramificationIdx`. -/
theorem idealVal_algebraMap_ramificationIdx
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver w.asIdeal]
    {x : 𝓞 L} (hx : x ≠ 0) :
    NumberField.idealVal v (algebraMap (𝓞 L) (𝓞 K) x) =
      Ideal.ramificationIdx v.asIdeal (𝓞 L) * NumberField.idealVal w x := by
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal v.asIdeal w.ne_bot]
  exact idealVal_algebraMap w v hx

/-- Base change for a rational integer. -/
theorem idealVal_natCast_of_liesOver
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver w.asIdeal]
    {p : ℕ} (hp : p ≠ 0) :
    NumberField.idealVal v (p : 𝓞 K) =
      (w.asIdeal.ramificationIdx' v.asIdeal) *
        NumberField.idealVal w (p : 𝓞 L) := by
  have hpL : (p : 𝓞 L) ≠ 0 := by simpa using hp
  have h := idealVal_algebraMap (L := L) (K := K) w v (x := (p : 𝓞 L)) hpL
  rwa [map_natCast] at h

/-- **Strict-inequality transfer.**  If `η - 1` is closer to `1` than `p` at
`w`, then its image is closer to `1` than `p` at any `v` lying over `w`. -/
theorem idealVal_algebraMap_lt
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver w.asIdeal]
    {η : 𝓞 L} {p : ℕ}
    (h : NumberField.idealVal w (η - 1) < NumberField.idealVal w (p : 𝓞 L)) :
    NumberField.idealVal v (algebraMap (𝓞 L) (𝓞 K) η - 1) <
      NumberField.idealVal v (p : 𝓞 K) := by
  have hpw : 0 < NumberField.idealVal w (p : 𝓞 L) := by omega
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hpw
  have he : w.asIdeal.ramificationIdx' v.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
      (p := w.asIdeal) (P := v.asIdeal) w.ne_bot
  have hpv : 0 < NumberField.idealVal v (p : 𝓞 K) := by
    rw [idealVal_natCast_of_liesOver w v hp]
    exact Nat.mul_pos (Nat.pos_of_ne_zero he) hpw
  rcases eq_or_ne (η - 1) 0 with h0 | hη
  · have hη1 : η = 1 := sub_eq_zero.mp h0
    have hzero : algebraMap (𝓞 L) (𝓞 K) η - 1 = 0 := by
      rw [hη1, map_one, sub_self]
    rw [hzero, idealVal_zero]
    exact hpv
  · have hsub : algebraMap (𝓞 L) (𝓞 K) η - 1
        = algebraMap (𝓞 L) (𝓞 K) (η - 1) := by
      rw [map_sub, map_one]
    rw [hsub, idealVal_algebraMap w v hη, idealVal_natCast_of_liesOver w v hp]
    exact (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero he)).mpr h

end NumberField

end NumberField

namespace Transversality

open IntermediateField

section NumberFieldTransfer

variable {K : Type*} [Field K] [NumberField K]

/-- Extend a height-one prime of `𝓞 L` over `(p)` to a height-one prime of
`𝓞 K` over the same rational prime. -/
theorem exists_heightOneSpectrum_over_of_dvd
    (L : IntermediateField ℚ K) (p : ℕ)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal ∣ Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L))) :
    ∃ W : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      W.asIdeal.comap (algebraMap (𝓞 L) (𝓞 K)) = w.asIdeal ∧
        W.asIdeal ∣ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
  obtain ⟨Q, hQprime, hQcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (R := 𝓞 L) (S := 𝓞 K)
      w.asIdeal (by simp)
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply w.ne_bot
    rw [← hQcomap, hbot,
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
  have hpw : (p : 𝓞 L) ∈ w.asIdeal :=
    (Ideal.span_singleton_le_iff_mem w.asIdeal).mp (Ideal.dvd_iff_le.mp hw)
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have h1 : (p : 𝓞 L) ∈ Ideal.comap (algebraMap (𝓞 L) (𝓞 K)) Q := by
      rw [hQcomap]
      exact hpw
    rw [Ideal.mem_comap] at h1
    simpa using h1
  exact ⟨⟨Q, hQprime, hQne⟩, hQcomap,
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hpQ)⟩

/-- **The full cyclotomic-prime lemma in a general number field.**  If
`η : K` is a primitive `d`-th root of unity with `d ∣ p` and `p > 2`, then some
prime `v` of `𝓞 K` over a rational prime dividing `p` satisfies
`idealVal v (η - 1) < idealVal v p`. -/
theorem cyclotomic_prime_valuation_numberField
    (p d : ℕ) [NeZero d] (hp : 2 < p) (hd : 1 < d) (hdp : d ∣ p)
    {η : K} (hη : IsPrimitiveRoot η d) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.asIdeal ∣ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ∧
        NumberField.idealVal v (hη.toInteger - 1) <
          NumberField.idealVal v (p : 𝓞 K) := by
  classical
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({η} : Set K)
  let ηL : L := IntermediateField.AdjoinSimple.gen ℚ η
  have hηL : IsPrimitiveRoot ηL d :=
    (IsPrimitiveRoot.coe_submonoidClass_iff (B := IntermediateField ℚ K)
      (N := L) (ζ := ηL)).mp hη
  have hcycl : IsCyclotomicExtension {d} ℚ L :=
    hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  obtain ⟨w, hw_dvd, hw_lt⟩ :=
    cyclotomic_prime_valuation (F := L) p d hp hd hdp (η := ηL) hηL
  obtain ⟨W, hW_comap, hW_dvd⟩ := exists_heightOneSpectrum_over_of_dvd L p w hw_dvd
  have hW_over : W.asIdeal.LiesOver w.asIdeal := ⟨hW_comap.symm⟩
  have hlt : NumberField.idealVal W
      (algebraMap (𝓞 L) (𝓞 K) hηL.toInteger - 1) <
        NumberField.idealVal W (p : 𝓞 K) :=
    NumberField.idealVal_algebraMap_lt w W hw_lt
  have htoInt : algebraMap (𝓞 L) (𝓞 K) hηL.toInteger = hη.toInteger := by
    apply NumberField.RingOfIntegers.ext
    rw [show (algebraMap (𝓞 L) (𝓞 K) hηL.toInteger : K) =
        algebraMap L K (hηL.toInteger : L) from rfl]
    change algebraMap L K ηL = η
    rw [IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [htoInt] at hlt
  exact ⟨W, hW_dvd, hlt⟩

end NumberFieldTransfer

end Transversality
