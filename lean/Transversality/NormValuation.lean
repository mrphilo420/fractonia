import Mathlib

namespace NumberField

section PrimesOverNat

variable (F : Type*) [Field F] [NumberField F]

private lemma span_natCast_int_ne_bot {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := by
  simpa [Ideal.span_singleton_eq_bot] using hℓ

private lemma span_natCast_int_isPrime {ℓ : ℕ} [hℓ : Fact ℓ.Prime] :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsPrime := by
  rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hℓ.out.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hℓ.out

private lemma span_natCast_int_isMaximal {ℓ : ℕ} [hℓ : Fact ℓ.Prime] :
    (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal :=
  (span_natCast_int_isPrime (ℓ := ℓ)).isMaximal (span_natCast_int_ne_bot hℓ.out.ne_zero)

omit [NumberField F] in
private lemma under_int_ne_bot (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.under ℤ ≠ ⊥ :=
  Ideal.under_ne_bot ℤ v.ne_bot

omit [NumberField F] in
private lemma prime_of_liesOver_span_nat {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))) : ℓ.Prime := by
  have hcomap : Ideal.span ({(ℓ : ℤ)} : Set ℤ) = v.asIdeal.under ℤ := hv.over
  have hne : Ideal.span ({(ℓ : ℤ)} : Set ℤ) ≠ ⊥ := hcomap ▸ under_int_ne_bot F v
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by simpa [Ideal.span_singleton_eq_bot] using hne
  exact Nat.prime_iff_prime_int.mpr
    ((Ideal.span_singleton_prime hℓ0).mp (hcomap ▸ v.isPrime.comap _))

/-- The set of height-one prime ideals of `𝓞 F` lying over `(ℓ) ⊂ ℤ` is finite for every
`ℓ : ℕ`. -/
theorem finite_setOf_liesOver_nat (ℓ : ℕ) :
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))}.Finite := by
  by_cases hℓ : ℓ.Prime
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
    have hne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := span_natCast_int_ne_bot hℓ.ne_zero
    have hfin : ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)).Finite := by
      rw [← IsDedekindDomain.coe_primesOverFinset hne]
      exact (IsDedekindDomain.primesOverFinset (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)).finite_toSet
    exact (hfin.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset
      fun v hv ↦ ⟨v.isPrime, hv⟩
  · have hempty : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
        v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ))} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hv ↦ hℓ (prime_of_liesOver_span_nat F hv)
    exact hempty ▸ Set.finite_empty

/-- The finite set of height-one prime ideals of `𝓞 F` lying over `(ℓ) ⊂ ℤ`.
When `ℓ` is not prime, this set is empty. -/
noncomputable def primesOverNat (ℓ : ℕ) : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  (finite_setOf_liesOver_nat F ℓ).toFinset

/-- Unfolding lemma for `NumberField.primesOverNat`. -/
theorem primesOverNat_def (ℓ : ℕ) :
    primesOverNat F ℓ = (finite_setOf_liesOver_nat F ℓ).toFinset := by rfl

/-- The ramification index $e(\mathfrak{p}_v \mid \ell)$ of a height-one prime `v` of `𝓞 F` over
`(ℓ) ⊂ ℤ`, equal to `Ideal.ramificationIdx v.asIdeal ℤ` when `v ∈ primesOverNat F ℓ` and `0`
otherwise. -/
noncomputable def ramificationIdxNat (ℓ : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℕ := by
  classical
  exact if v ∈ primesOverNat F ℓ then Ideal.ramificationIdx v.asIdeal ℤ else 0

/-- Unfolding lemma for `NumberField.ramificationIdxNat`. -/
theorem ramificationIdxNat_def (ℓ : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [Decidable (v ∈ primesOverNat F ℓ)] :
    ramificationIdxNat F ℓ v =
      if v ∈ primesOverNat F ℓ then Ideal.ramificationIdx v.asIdeal ℤ else 0 := by
  classical
  unfold ramificationIdxNat
  split_ifs <;> rfl

/-- The inertia degree $f(\mathfrak{p}_v \mid \ell)$ of a height-one prime `v` of `𝓞 F` over
`(ℓ) ⊂ ℤ`, equal to `Ideal.inertiaDeg v.asIdeal ℤ` when `v ∈ primesOverNat F ℓ` and `0`
otherwise. -/
noncomputable def inertiaDegNat (ℓ : ℕ)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : ℕ := by
  classical
  exact if v ∈ primesOverNat F ℓ then Ideal.inertiaDeg v.asIdeal ℤ else 0

/-- Unfolding lemma for `NumberField.inertiaDegNat`. -/
theorem inertiaDegNat_def (ℓ : ℕ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [Decidable (v ∈ primesOverNat F ℓ)] :
    inertiaDegNat F ℓ v =
      if v ∈ primesOverNat F ℓ then Ideal.inertiaDeg v.asIdeal ℤ else 0 := by
  classical
  unfold inertiaDegNat
  split_ifs <;> rfl

variable {F}

@[simp, grind =]
theorem mem_primesOverNat_iff {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} :
    v ∈ primesOverNat F ℓ ↔ v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) :=
  Set.Finite.mem_toFinset _

/-- When `ℓ` is not prime, no height-one prime of `𝓞 F` lies over `(ℓ)`. -/
theorem primesOverNat_eq_empty_of_not_prime {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) :
    primesOverNat F ℓ = ∅ := by
  ext v
  simp only [mem_primesOverNat_iff, Finset.notMem_empty, iff_false]
  exact fun hv ↦ hℓ (prime_of_liesOver_span_nat F hv)

/-- For `v ∈ primesOverNat F ℓ`, `ramificationIdxNat F ℓ v` equals
`Ideal.ramificationIdx v.asIdeal ℤ`. -/
theorem ramificationIdxNat_of_mem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) :
    ramificationIdxNat F ℓ v = Ideal.ramificationIdx v.asIdeal ℤ := by
  classical simp [ramificationIdxNat_def, hv]

/-- For `v ∉ primesOverNat F ℓ`, `ramificationIdxNat F ℓ v = 0`. -/
theorem ramificationIdxNat_of_notMem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesOverNat F ℓ) : ramificationIdxNat F ℓ v = 0 := by
  classical simp [ramificationIdxNat_def, hv]

/-- For `v ∈ primesOverNat F ℓ`, `inertiaDegNat F ℓ v` equals `Ideal.inertiaDeg v.asIdeal ℤ`. -/
theorem inertiaDegNat_of_mem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) :
    inertiaDegNat F ℓ v = Ideal.inertiaDeg v.asIdeal ℤ := by
  classical simp [inertiaDegNat_def, hv]

/-- For `v ∉ primesOverNat F ℓ`, `inertiaDegNat F ℓ v = 0`. -/
theorem inertiaDegNat_of_notMem {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesOverNat F ℓ) : inertiaDegNat F ℓ v = 0 := by
  classical simp [inertiaDegNat_def, hv]

/-- For a prime `ℓ` and any height-one prime `v`, `ramificationIdxNat F ℓ v` agrees with
`(Ideal.span {(ℓ : ℤ)}).ramificationIdx' v.asIdeal`. -/
theorem ramificationIdxNat_eq_ramificationIdx' {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    ramificationIdxNat F ℓ v = (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).ramificationIdx' v.asIdeal := by
  have hne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := span_natCast_int_ne_bot hℓ.out.ne_zero
  by_cases hv : v ∈ primesOverNat F ℓ
  · have : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) := mem_primesOverNat_iff.mp hv
    rw [ramificationIdxNat_of_mem hv,
      Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) v.asIdeal hne]
  · rw [ramificationIdxNat_of_notMem hv,
      Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count
        (Ideal.map_ne_bot_of_ne_bot hne) v.isPrime v.ne_bot,
      eq_comm, Multiset.count_eq_zero]
    intro hmem
    have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
    exact hv (mem_primesOverNat_iff.mpr ((Ideal.liesOver_iff_dvd_map v.isPrime.ne_top).mpr
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)))

/-- The additive valuation `v(x)` of an algebraic integer `x : 𝓞 F` at a height-one prime `v`,
defined as the multiplicity of `v.asIdeal` in the prime factorization of `(x)`. Defaults to `0` at
`x = 0`. -/
noncomputable def idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 F)))).count v.asIdeal

/-- Unfolding lemma for `NumberField.idealVal`. -/
theorem idealVal_def (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    idealVal v x =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({x} : Set (𝓞 F)))).count
        v.asIdeal := by rfl

@[simp]
theorem idealVal_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : idealVal v 0 = 0 := by
  rw [idealVal_def, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot,
    UniqueFactorizationMonoid.normalizedFactors_zero, Multiset.count_zero]

@[simp]
theorem idealVal_one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : idealVal v 1 = 0 := by
  rw [idealVal_def, Ideal.span_singleton_one, ← Ideal.one_eq_top,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]

/-- `idealVal` is additive on nonzero products in `𝓞 F`. -/
theorem idealVal_mul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    idealVal v (x * y) = idealVal v x + idealVal v y := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have hyI : Ideal.span ({y} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hy
  rw [idealVal_def, ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hxI hyI, Multiset.count_add,
    idealVal_def, idealVal_def]

/-- `idealVal` scales linearly under natural-number powers in `𝓞 F`. -/
theorem idealVal_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (n : ℕ) :
    idealVal v (x ^ n) = n * idealVal v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [zero_pow hn]
  · induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, idealVal_mul v (pow_ne_zero k hx) hx, ih, Nat.succ_mul]

/-- Divisibility of a nonzero principal ideal `(x)` by `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem pow_dvd_span_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    v.asIdeal ^ k ∣ Ideal.span ({x} : Set (𝓞 F)) ↔ k ≤ idealVal v x := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx
  have hvirr : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero k v.ne_bot) hxI,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hvirr, normalize_eq,
    Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le, idealVal_def]

/-- Containment of a nonzero principal ideal `(x)` in `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem span_le_pow_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    Ideal.span ({x} : Set (𝓞 F)) ≤ v.asIdeal ^ k ↔ k ≤ idealVal v x := by
  rw [← Ideal.dvd_iff_le, pow_dvd_span_iff_le_idealVal v hx k]

/-- Membership of a nonzero algebraic integer `x` in `v.asIdeal ^ k` is equivalent to
`k ≤ idealVal v x`. -/
theorem mem_pow_iff_le_idealVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) :
    x ∈ v.asIdeal ^ k ↔ k ≤ idealVal v x := by
  rw [← Ideal.span_singleton_le_iff_mem, span_le_pow_iff_le_idealVal v hx k]

/-- The valuation of a rational prime `ℓ` at a height-one prime `v` equals its ramification index
`ramificationIdxNat F ℓ v`. -/
theorem idealVal_natCast_eq_ramificationIdxNat (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    idealVal v (ℓ : 𝓞 F) = ramificationIdxNat F ℓ v := by
  have hmap : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span ({(ℓ : 𝓞 F)} : Set (𝓞 F)) := by simp [Ideal.map_span]
  have hmap_ne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  rw [ramificationIdxNat_eq_ramificationIdx',
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap_ne v.isPrime v.ne_bot,
    hmap, idealVal_def]

/-- Positivity of the ramification index at every height-one prime lying over `(ℓ)`. -/
theorem ramificationIdxNat_pos {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) : 0 < ramificationIdxNat F ℓ v := by
  rw [ramificationIdxNat_of_mem hv]
  exact Ideal.ramificationIdx_pos v.asIdeal ℤ

/-- Positivity of the inertia degree at every height-one prime lying over `(ℓ)`. -/
theorem inertiaDegNat_pos {ℓ : ℕ} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesOverNat F ℓ) : 0 < inertiaDegNat F ℓ v := by
  rw [inertiaDegNat_of_mem hv]
  exact Ideal.inertiaDeg_pos v.asIdeal ℤ

variable (F) in
/-- **Fundamental identity over a rational prime**: for any number field `F` and rational prime
`ℓ`, $\sum_{v \mid \ell} e_v f_v = [F : \mathbb{Q}]$. -/
theorem sum_ramificationIdxNat_mul_inertiaDegNat (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∑ v ∈ primesOverNat F ℓ, ramificationIdxNat F ℓ v * inertiaDegNat F ℓ v =
      Module.finrank ℚ F := by
  classical
  have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsPrime := span_natCast_int_isPrime
  have : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)).IsMaximal := span_natCast_int_isMaximal
  have hne : (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) ≠ ⊥ := span_natCast_int_ne_bot hℓ.out.ne_zero
  have hfin : ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)).Finite := by
    rw [← IsDedekindDomain.coe_primesOverFinset hne]
    exact (IsDedekindDomain.primesOverFinset (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)).finite_toSet
  let : Fintype ((Ideal.span ({(ℓ : ℤ)} : Set ℤ)).primesOver (𝓞 F)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank F] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun v hv ↦ ⟨v.asIdeal, v.isPrime, mem_primesOverNat_iff.mp hv⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h))
    (fun q _ ↦ ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver hne q.2⟩,
      mem_primesOverNat_iff.mpr q.2.2, rfl⟩)
    (fun v hv ↦ by rw [ramificationIdxNat_of_mem hv, inertiaDegNat_of_mem hv])

variable (F) in
/-- Every rational prime `ℓ` has at least one height-one prime ideal of `𝓞 F` lying over it. -/
theorem nonempty_primesOverNat (ℓ : ℕ) [Fact ℓ.Prime] : (primesOverNat F ℓ).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := sum_ramificationIdxNat_mul_inertiaDegNat F ℓ
  rw [h, Finset.sum_empty] at hsum
  exact (Module.finrank_pos (R := ℚ) (M := F)).ne hsum

/-- The absolute ideal norm of a height-one prime `v ∈ primesOverNat F ℓ` is `ℓ ^ f_v`. -/
theorem absNorm_eq_pow_inertiaDegNat {ℓ : ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) :
    Ideal.absNorm v.asIdeal = ℓ ^ inertiaDegNat F ℓ v := by
  have : v.asIdeal.LiesOver (Ideal.span ({(ℓ : ℤ)} : Set ℤ)) := mem_primesOverNat_iff.mp hv
  rw [inertiaDegNat_of_mem hv, Ideal.pow_inertiaDeg]

omit [NumberField F] in
private lemma exists_prime_liesOver_of_heightOne (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    ∃ q : ℕ, q.Prime ∧ v.asIdeal.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  let p : Ideal ℤ := v.asIdeal.under ℤ
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal p
  change p = Ideal.span ({z} : Set ℤ) at hz
  have hz_ne : z ≠ 0 := fun h0 ↦ (show p ≠ ⊥ from under_int_ne_bot F v)
    (by rw [hz, h0, Ideal.span_singleton_zero])
  have hz_prime : Prime z :=
    (Ideal.span_singleton_prime hz_ne).mp (hz ▸ v.isPrime.comap (algebraMap ℤ (𝓞 F)))
  refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hz_prime, ⟨?_⟩⟩
  change Ideal.span ({(z.natAbs : ℤ)} : Set ℤ) = p
  rw [hz, Ideal.span_singleton_eq_span_singleton]
  exact (Int.associated_natAbs z).symm

private lemma padicValNat_absNorm_heightOne (ℓ : ℕ) [Fact ℓ.Prime]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    padicValNat ℓ (Ideal.absNorm v.asIdeal) = inertiaDegNat F ℓ v := by
  by_cases hv : v ∈ primesOverNat F ℓ
  · rw [absNorm_eq_pow_inertiaDegNat hv, padicValNat.prime_pow]
  · obtain ⟨q, hq, hqlies⟩ := exists_prime_liesOver_of_heightOne v
    have : Fact q.Prime := ⟨hq⟩
    have hvq : v ∈ primesOverNat F q := mem_primesOverNat_iff.mpr hqlies
    have hne : ℓ ≠ q := fun h ↦ hv (h ▸ hvq)
    rw [absNorm_eq_pow_inertiaDegNat hvq, padicValNat_prime_prime_pow _ hne,
      inertiaDegNat_of_notMem hv]

private lemma padicValNat_multiset_prod {ℓ : ℕ} [Fact ℓ.Prime] (s : Multiset ℕ)
    (hs : ∀ a ∈ s, a ≠ 0) :
    padicValNat ℓ s.prod = (s.map (padicValNat ℓ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      padicValNat.mul (hs a (Multiset.mem_cons_self a t))
        (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), ih ht]
private lemma multiset_map_sum_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (s : Multiset α) (g : α → ℕ) :
    (s.map g).sum = ∑ a ∈ s.toFinset, s.count a * g a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha,
        ← Finset.add_sum_erase _ _ ha]
      have hrest : ∑ x ∈ t.toFinset.erase a, Multiset.count x (a ::ₘ t) * g x =
          ∑ x ∈ t.toFinset.erase a, Multiset.count x t * g x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, Nat.succ_mul]
      omega
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, one_mul]
      exact congrArg (g a + ·) (Finset.sum_congr rfl fun x hx ↦ by
        have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne])

/-- **Ideal norm-valuation factorization**: for any nonzero integral ideal `I` of `𝓞 F` and
rational prime `ℓ`, the `ℓ`-adic valuation of `Ideal.absNorm I` equals the inertia-weighted sum of
multiplicities of `v.asIdeal` in `I` over all `v ∈ primesOverNat F ℓ`. -/
theorem padicValNat_absNorm_eq_sum_inertiaDegNat (ℓ : ℕ) [Fact ℓ.Prime]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    padicValNat ℓ (Ideal.absNorm I) =
      ∑ v ∈ primesOverNat F ℓ,
        (UniqueFactorizationMonoid.normalizedFactors I).count v.asIdeal * inertiaDegNat F ℓ v := by
  classical
  let s := UniqueFactorizationMonoid.normalizedFactors I
  have hs_ne : ∀ a ∈ s.map Ideal.absNorm, a ≠ 0 := by
    intro a ha
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha
    exact Ideal.absNorm_eq_zero_iff.not.mpr (by
      simpa [Ideal.zero_eq_bot] using
        (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero)
  rw [show Ideal.absNorm I = (s.map Ideal.absNorm).prod by
      rw [← Ideal.prod_normalizedFactors_eq_self hI, map_multiset_prod],
    padicValNat_multiset_prod _ hs_ne, Multiset.map_map, multiset_map_sum_eq_sum_toFinset]
  let f : Ideal (𝓞 F) → ℕ := fun P ↦ s.count P * padicValNat ℓ (Ideal.absNorm P)
  let T : Finset (Ideal (𝓞 F)) :=
    (primesOverNat F ℓ).image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hsub : ∑ P ∈ s.toFinset, f P = ∑ P ∈ s.toFinset ∪ T, f P :=
    Finset.sum_subset Finset.subset_union_left fun P _ hPn ↦ by
      simp [f, Multiset.count_eq_zero.mpr (by simpa using hPn)]
  have hsup : ∑ P ∈ T, f P = ∑ P ∈ s.toFinset ∪ T, f P := by
    refine Finset.sum_subset Finset.subset_union_right fun P hPu hPn ↦ ?_
    have hPs : P ∈ s :=
      (Finset.mem_union.mp hPu).elim Multiset.mem_toFinset.mp (fun h ↦ absurd h hPn)
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPs
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
      ⟨P, Ideal.isPrime_of_prime hp, by simpa [Ideal.zero_eq_bot] using hp.ne_zero⟩
    have hvnot : v ∉ primesOverNat F ℓ := fun hv ↦ hPn (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    simp [f, show padicValNat ℓ (Ideal.absNorm P) = 0 from by
      change padicValNat ℓ (Ideal.absNorm v.asIdeal) = 0
      rw [padicValNat_absNorm_heightOne ℓ v, inertiaDegNat_of_notMem hvnot]]
  change ∑ P ∈ s.toFinset, f P = _
  rw [hsub, ← hsup, Finset.sum_image (fun _ _ _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [show f v.asIdeal = s.count v.asIdeal * padicValNat ℓ (Ideal.absNorm v.asIdeal) from rfl,
      padicValNat_absNorm_heightOne ℓ v]

/-- **Main Norm-Valuation Factorization Theorem**: for any nonzero algebraic integer `x : 𝓞 F` and
rational prime `ℓ`,
$$v_\ell\bigl(|\mathrm{N}_{\mathcal{O}_F/\mathbb{Z}}(x)|\bigr)
  = \sum_{v \mid \ell} v(x) \cdot f_v.$$ -/
theorem padicValNat_natAbs_norm_eq_sum_inertiaDegNat (ℓ : ℕ) [Fact ℓ.Prime]
    {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs =
      ∑ v ∈ primesOverNat F ℓ, idealVal v x * inertiaDegNat F ℓ v := by
  have hxI : Ideal.span ({x} : Set (𝓞 F)) ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hx
  rw [← Ideal.absNorm_span_singleton, padicValNat_absNorm_eq_sum_inertiaDegNat ℓ hxI]
  rfl

/-- Each prime `v ∈ primesOverNat F ℓ` contributes at most `padicValNat ℓ (Algebra.norm ℤ x).natAbs`
to the `ℓ`-adic valuation of the norm. -/
theorem mul_inertiaDegNat_le_padicValNat_natAbs_norm {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} (hx : x ≠ 0) :
    idealVal v x * inertiaDegNat F ℓ v ≤ padicValNat ℓ (Algebra.norm ℤ x).natAbs := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx]
  exact Finset.single_le_sum (f := fun w ↦ idealVal w x * inertiaDegNat F ℓ w)
    (fun _ _ ↦ Nat.zero_le _) hv

/-- For every `v ∈ primesOverNat F ℓ` and `x : 𝓞 F`, `ℓ ^ (idealVal v x * inertiaDegNat F ℓ v)`
divides `(Algebra.norm ℤ x).natAbs`. -/
theorem pow_mul_inertiaDegNat_dvd_natAbs_norm {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) (x : 𝓞 F) :
    ℓ ^ (idealVal v x * inertiaDegNat F ℓ v) ∣ (Algebra.norm ℤ x).natAbs := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm_ne : (Algebra.norm ℤ x).natAbs ≠ 0 := by
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.span_singleton_eq_bot] using hx)
    rw [padicValNat_dvd_iff_le hnorm_ne]
    exact mul_inertiaDegNat_le_padicValNat_natAbs_norm hv hx

/-- If `k ≤ idealVal v x` for `v ∈ primesOverNat F ℓ`, then `ℓ ^ (k * inertiaDegNat F ℓ v)` divides
`(Algebra.norm ℤ x).natAbs`. -/
theorem pow_mul_inertiaDegNat_dvd_natAbs_norm_of_le_idealVal {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} {k : ℕ} (hk : k ≤ idealVal v x) :
    ℓ ^ (k * inertiaDegNat F ℓ v) ∣ (Algebra.norm ℤ x).natAbs :=
  (Nat.pow_dvd_pow ℓ (Nat.mul_le_mul_right _ hk)).trans
    (pow_mul_inertiaDegNat_dvd_natAbs_norm hv x)

/-- If `k ≤ idealVal v x` for `v ∈ primesOverNat F ℓ`, then `ℓ ^ k` divides
`(Algebra.norm ℤ x).natAbs`. -/
theorem pow_dvd_natAbs_norm_of_le_idealVal {ℓ : ℕ} [Fact ℓ.Prime]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ)
    {x : 𝓞 F} {k : ℕ} (hk : k ≤ idealVal v x) :
    ℓ ^ k ∣ (Algebra.norm ℤ x).natAbs :=
  (Nat.pow_dvd_pow ℓ (Nat.le_mul_of_pos_right k (inertiaDegNat_pos hv))).trans
    (pow_mul_inertiaDegNat_dvd_natAbs_norm_of_le_idealVal hv hk)

/-- When a unique prime `v₀` of `𝓞 F` lies over `ℓ`, the `ℓ`-adic valuation of the norm of a
nonzero `x : 𝓞 F` equals `idealVal v₀ x * inertiaDegNat F ℓ v₀`. -/
theorem padicValNat_natAbs_norm_eq_of_unique_prime {ℓ : ℕ} [Fact ℓ.Prime]
    {v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (huniq : primesOverNat F ℓ = {v₀})
    {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs = idealVal v₀ x * inertiaDegNat F ℓ v₀ := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx, huniq, Finset.sum_singleton]

/-- If `ℓ` splits completely in `F` (meaning `(primesOverNat F ℓ).card = [F : ℚ]`), then every
prime `v ∈ primesOverNat F ℓ` satisfies `e_v = 1` and `f_v = 1`. -/
theorem ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_totally_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hsplit : (primesOverNat F ℓ).card = Module.finrank ℚ F)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (hv : v ∈ primesOverNat F ℓ) :
    ramificationIdxNat F ℓ v = 1 ∧ inertiaDegNat F ℓ v = 1 := by
  have hle : ∀ w ∈ primesOverNat F ℓ, 1 ≤ ramificationIdxNat F ℓ w * inertiaDegNat F ℓ w :=
    fun w hw ↦ Nat.mul_pos (ramificationIdxNat_pos hw) (inertiaDegNat_pos hw)
  have heq : ∑ _w ∈ primesOverNat F ℓ, 1 =
      ∑ w ∈ primesOverNat F ℓ, ramificationIdxNat F ℓ w * inertiaDegNat F ℓ w := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsplit, sum_ramificationIdxNat_mul_inertiaDegNat]
  exact mul_eq_one.mp (((Finset.sum_eq_sum_iff_of_le hle).mp heq v hv).symm)

/-- When `ℓ` splits completely in `F`, the `ℓ`-adic valuation of the norm of a nonzero `x : 𝓞 F`
is the unweighted sum $\sum_{v \mid \ell} v(x)$. -/
theorem padicValNat_natAbs_norm_eq_sum_of_totally_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hsplit : (primesOverNat F ℓ).card = Module.finrank ℚ F) {x : 𝓞 F} (hx : x ≠ 0) :
    padicValNat ℓ (Algebra.norm ℤ x).natAbs =
      ∑ v ∈ primesOverNat F ℓ, idealVal v x := by
  rw [padicValNat_natAbs_norm_eq_sum_inertiaDegNat ℓ hx]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [(ramificationIdxNat_eq_one_and_inertiaDegNat_eq_one_of_totally_split hsplit hv).2, mul_one]

end PrimesOverNat

end NumberField
