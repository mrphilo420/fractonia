import Mathlib

/-!
# Connectedness of the q-sheet cover

For `m q : ℕ` with `q > 0` and `gcd(m,q) = 1`, the surface

  Σ_{m,q} = { (z,w) : z ≠ 0 ∧ w^q = z^m }

is connected.

The proof is the Bézout parametrization

  Ψ : ℂˣ → Σ_{m,q},   Ψ(u) = (u^q, u^m).

It is continuous.  If `r*q + s*m = 1`, then for any `(z,w)` in the surface,

  u = z^r * w^s

satisfies `u^q = z` and `u^m = w`; this is the surjectivity of `Ψ`.
Since `ℂˣ` is path-connected, its continuous image `Σ_{m,q}` is connected.

This formalizes the monodromy/connectedness step, without covering-space
theory.
The second half formalizes the completion at `z = 0` and the local branched
cover: `fullMap u = (u^q, u^m)` is a homeomorphism onto the completion, the
projection is `u^q`, the fibre over `0` is a single point, and the fibre over
`z ≠ 0` has exactly `q` points.

Status: PROVED (kernel-checked, standard axioms only).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RiemannCover

open Complex

noncomputable section

/-- The q-sheet cover `w^q = z^m` over `ℂ*`. -/
def Surface (m q : ℕ) : Type :=
  {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ^ q = p.1 ^ m}

instance (m q : ℕ) : TopologicalSpace (Surface m q) :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ^ q = p.1 ^ m})

/-- The Bézout parametrization `u ↦ (u^q, u^m)`. -/
def surfaceMap (m q : ℕ) : ℂˣ → Surface m q :=
  fun u =>
    ⟨((u : ℂ) ^ q, (u : ℂ) ^ m), by
      refine ⟨pow_ne_zero q (Units.ne_zero u), ?_⟩
      rw [← pow_mul, ← pow_mul, mul_comm]⟩

/-- The parametrization is continuous. -/
theorem surfaceMap_continuous (m q : ℕ) : Continuous (surfaceMap m q) := by
  apply Continuous.subtype_mk
  fun_prop

/-- Bézout: if `gcd(m,q) = 1`, every surface point is `(u^q, u^m)`. -/
theorem exists_unit_of_pow_eq
    (m q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime m q)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ^ q = z ^ m) :
    ∃ u : ℂˣ, (u : ℂ) ^ q = z ∧ (u : ℂ) ^ m = w := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hq)] at hw
    exact (pow_ne_zero m hz) hw.symm
  have hgcd : Nat.gcd m q = 1 := hcop
  let r : ℤ := Nat.gcdB m q
  let s : ℤ := Nat.gcdA m q
  have hrs : r * (q : ℤ) + s * (m : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hgcd] at h
    dsimp [r, s]
    ring_nf at h ⊢
    linarith
  let Z : ℂˣ := Units.mk0 z hz
  let W : ℂˣ := Units.mk0 w hw0
  have hWZ : W ^ (q : ℤ) = Z ^ (m : ℤ) := by
    ext
    simp [Z, W, hw]
  let U : ℂˣ := Z ^ r * W ^ s
  have hUq : U ^ (q : ℤ) = Z := by
    calc
      U ^ (q : ℤ) = (Z ^ r * W ^ s) ^ (q : ℤ) := rfl
      _ = (Z ^ r) ^ (q : ℤ) * (W ^ s) ^ (q : ℤ) := by
        rw [mul_zpow]
      _ = Z ^ (r * (q : ℤ)) * W ^ (s * (q : ℤ)) := by
        rw [zpow_mul, zpow_mul]
      _ = Z ^ (r * (q : ℤ)) * W ^ ((q : ℤ) * s) := by
        rw [show s * (q : ℤ) = (q : ℤ) * s by ring]
      _ = Z ^ (r * (q : ℤ)) * (W ^ (q : ℤ)) ^ s := by
        simpa only [zpow_natCast] using
          congrArg (fun x => Z ^ (r * (q : ℤ)) * x) (zpow_mul W (q : ℤ) s)
      _ = Z ^ (r * (q : ℤ)) * (Z ^ (m : ℤ)) ^ s := by
        rw [hWZ]
      _ = Z ^ (r * (q : ℤ)) * Z ^ ((m : ℤ) * s) := by
        simpa only [zpow_natCast] using
          congrArg (fun x => Z ^ (r * (q : ℤ)) * x) (zpow_mul Z (m : ℤ) s).symm
      _ = Z ^ (r * (q : ℤ) + (m : ℤ) * s) := by
        rw [zpow_add]
      _ = Z := by
        have : r * (q : ℤ) + (m : ℤ) * s = 1 := by linarith
        rw [this, zpow_one]
  have hUm : U ^ (m : ℤ) = W := by
    calc
      U ^ (m : ℤ) = (Z ^ r * W ^ s) ^ (m : ℤ) := rfl
      _ = (Z ^ r) ^ (m : ℤ) * (W ^ s) ^ (m : ℤ) := by
        rw [mul_zpow]
      _ = Z ^ (r * (m : ℤ)) * W ^ (s * (m : ℤ)) := by
        rw [zpow_mul, zpow_mul]
      _ = Z ^ (r * (m : ℤ)) * W ^ (1 - r * (q : ℤ)) := by
        have : s * (m : ℤ) = 1 - r * (q : ℤ) := by linarith
        rw [this]
      _ = Z ^ (r * (m : ℤ)) * (W * W ^ (-(r * (q : ℤ)))) := by
        rw [show (1 : ℤ) - r * (q : ℤ) = 1 + (-(r * (q : ℤ))) by ring]
        rw [zpow_add, zpow_one]
      _ = Z ^ (r * (m : ℤ)) * (W * W ^ ((q : ℤ) * (-r))) := by
        rw [show -(r * (q : ℤ)) = (q : ℤ) * (-r) by ring]
      _ = Z ^ (r * (m : ℤ)) * (W * (W ^ (q : ℤ)) ^ (-r)) := by
        simpa only [zpow_natCast] using
          congrArg (fun x => Z ^ (r * (m : ℤ)) * (W * x)) (zpow_mul W (q : ℤ) (-r))
      _ = Z ^ (r * (m : ℤ)) * (W * (Z ^ (m : ℤ)) ^ (-r)) := by
        rw [hWZ]
      _ = W * (Z ^ (r * (m : ℤ)) * (Z ^ (m : ℤ)) ^ (-r)) := by
        ac_rfl
      _ = W * (Z ^ (r * (m : ℤ)) * Z ^ ((m : ℤ) * (-r))) := by
        simpa only [zpow_natCast] using
          congrArg (fun x => W * (Z ^ (r * (m : ℤ)) * x))
            (zpow_mul Z (m : ℤ) (-r)).symm
      _ = W * Z ^ (r * (m : ℤ) + (m : ℤ) * (-r)) := by
        rw [zpow_add]
      _ = W := by
        have : r * (m : ℤ) + (m : ℤ) * (-r) = 0 := by ring
        rw [this, zpow_zero, mul_one]
  refine ⟨U, ?_, ?_⟩
  · simpa [Z, zpow_natCast] using congrArg (fun u : ℂˣ => (u : ℂ)) hUq
  · simpa [W, zpow_natCast] using congrArg (fun u : ℂˣ => (u : ℂ)) hUm

/-- The parametrization is surjective when `gcd(m,q) = 1`. -/
theorem surfaceMap_surjective
    (m q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    Function.Surjective (surfaceMap m q) := by
  rintro ⟨⟨z, w⟩, hz, hw⟩
  obtain ⟨u, huq, hum⟩ := exists_unit_of_pow_eq m q hq hcop hz hw
  refine ⟨u, ?_⟩
  apply Subtype.ext
  simp [surfaceMap, huq, hum]

/-- The q-sheet cover is connected when `gcd(m,q) = 1`. -/
theorem surface_connected
    (m q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    ConnectedSpace (Surface m q) :=
  (surfaceMap_surjective m q hq hcop).connectedSpace (surfaceMap_continuous m q)


/-! ## The completion at `z = 0` and the local branched cover -/

/-- The full completion `w^q = z^m`, including `(0,0)`. -/
def SurfaceBar (m q : ℕ) : Type :=
  {p : ℂ × ℂ // p.2 ^ q = p.1 ^ m}

instance (m q : ℕ) : TopologicalSpace (SurfaceBar m q) :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.2 ^ q = p.1 ^ m})

instance (m q : ℕ) : T2Space (SurfaceBar m q) :=
  inferInstanceAs (T2Space {p : ℂ × ℂ // p.2 ^ q = p.1 ^ m})

/-- The base coordinate of a point of the completion. -/
def SurfaceBar.base {m q : ℕ} (p : SurfaceBar m q) : ℂ := (p.val : ℂ × ℂ).1

/-- The global model `u ↦ (u^q, u^m)` of the completion. -/
def fullMap (m q : ℕ) : ℂ → SurfaceBar m q :=
  fun u =>
    ⟨((u) ^ q, (u) ^ m), by
      rw [← pow_mul, ← pow_mul, mul_comm]⟩

/-- The global model is continuous. -/
theorem fullMap_continuous (m q : ℕ) : Continuous (fullMap m q) := by
  apply Continuous.subtype_mk
  fun_prop

/-- The global model is onto the completion when `gcd(m,q) = 1`. -/
theorem fullMap_surjective
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    Function.Surjective (fullMap m q) := by
  rintro ⟨⟨z, w⟩, hw⟩
  by_cases hz : z = 0
  · subst z
    have hw0 : w = 0 := by
      have : w ^ q = 0 := by
        simpa only [zero_pow (Nat.ne_of_gt hq), zero_pow (Nat.ne_of_gt hm)] using hw
      exact (pow_eq_zero_iff (Nat.ne_of_gt hq)).mp this
    subst w
    refine ⟨0, ?_⟩
    apply Subtype.ext
    simp [fullMap, zero_pow (Nat.ne_of_gt hq), zero_pow (Nat.ne_of_gt hm)]
  · obtain ⟨u, huq, hum⟩ := exists_unit_of_pow_eq m q hq hcop hz hw
    refine ⟨(u : ℂ), ?_⟩
    apply Subtype.ext
    simp [fullMap, huq, hum]

/-- The global model is injective when `gcd(m,q) = 1`. -/
theorem fullMap_injective
    (m q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    Function.Injective (fullMap m q) := by
  intro u v h
  have huq : u ^ q = v ^ q := congrArg (fun p : SurfaceBar m q => p.val.1) h
  have hum : u ^ m = v ^ m := congrArg (fun p : SurfaceBar m q => p.val.2) h
  have hgcd : Nat.gcd m q = 1 := hcop
  let r : ℤ := Nat.gcdB m q
  let s : ℤ := Nat.gcdA m q
  have hrs : r * (q : ℤ) + s * (m : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hgcd] at h
    dsimp [r, s]
    ring_nf at h ⊢
    linarith
  by_cases hv : v = 0
  · subst v
    have hu0 : u ^ q = 0 := by
      simpa only [zero_pow (Nat.ne_of_gt hq)] using huq
    have hu : u = 0 := (pow_eq_zero_iff (Nat.ne_of_gt hq)).mp hu0
    exact hu
  · have hu : u ≠ 0 := by
      intro hu0
      subst u
      have : v ^ q = 0 := by
        simpa only [zero_pow (Nat.ne_of_gt hq)] using huq.symm
      exact hv ((pow_eq_zero_iff (Nat.ne_of_gt hq)).mp this)
    let t : ℂ := u / v
    have htq : t ^ q = 1 := by
      dsimp [t]
      rw [div_pow]
      field_simp [hv]
      rw [huq]
    have htm : t ^ m = 1 := by
      dsimp [t]
      rw [div_pow]
      field_simp [hv]
      rw [hum]
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, zero_pow (Nat.ne_of_gt hq)] at htq
      exact zero_ne_one htq
    let T : ℂˣ := Units.mk0 t ht0
    have hTq : T ^ (q : ℤ) = 1 := by
      ext
      simpa [T, zpow_natCast] using htq
    have hTm : T ^ (m : ℤ) = 1 := by
      ext
      simpa [T, zpow_natCast] using htm
    have hT : T = 1 := by
      calc
        T = T ^ (1 : ℤ) := by rw [zpow_one]
        _ = T ^ (r * (q : ℤ) + s * (m : ℤ)) := by rw [hrs]
        _ = (T ^ (q : ℤ)) ^ r * (T ^ (m : ℤ)) ^ s := by
          rw [zpow_add, zpow_mul', zpow_mul']
        _ = 1 := by rw [hTq, hTm]; simp
    have ht : t = 1 := by
      simpa [T] using congrArg (fun x : ℂˣ => (x : ℂ)) hT
    have ht' : u / v = 1 := by simpa [t] using ht
    field_simp [hv] at ht'
    exact ht'

/-- The completion is connected. -/
theorem surfaceBar_connected
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    ConnectedSpace (SurfaceBar m q) :=
  (fullMap_surjective m q hm hq hcop).connectedSpace (fullMap_continuous m q)

/-- The projection of the global model is the q-th power map. -/
theorem fullMap_projection (m q : ℕ) (u : ℂ) :
    (fullMap m q u).val.1 = u ^ q := rfl

/-- The only point over `z = 0` is `(0,0)`. -/
theorem fiber_zero
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (p : SurfaceBar m q) (hp : p.val.1 = 0) :
    p = fullMap m q 0 := by
  obtain ⟨⟨z, w⟩, hw⟩ := p
  have hz : z = 0 := hp
  subst z
  have hw0 : w = 0 := by
    have : w ^ q = 0 := by
      simpa only [zero_pow (Nat.ne_of_gt hq), zero_pow (Nat.ne_of_gt hm)] using hw
    exact (pow_eq_zero_iff (Nat.ne_of_gt hq)).mp this
  subst w
  apply Subtype.ext
  simp [fullMap, zero_pow (Nat.ne_of_gt hq), zero_pow (Nat.ne_of_gt hm)]


/-- The q-th power map has exactly `q` roots over a nonzero point. -/
theorem card_pow_fiber (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : z ≠ 0) :
    Nat.card {u : ℂ // u ^ q = z} = q := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨u0, hu0⟩ := (Complex.isOpenQuotientMap_pow q).surjective z
  change u0 ^ q = z at hu0
  have hu0ne : u0 ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hq)] at hu0
    exact hz hu0.symm
  let f : rootsOfUnity q ℂ → {u : ℂ // u ^ q = z} := fun ζ =>
    ⟨u0 * (ζ : ℂˣ), by
      have hζ : ((ζ : ℂˣ) : ℂ) ^ q = 1 := by
        have h := (_root_.mem_rootsOfUnity q ζ.val).mp ζ.property
        simpa using congrArg (fun x : ℂˣ => (x : ℂ)) h
      rw [mul_pow, hu0, hζ, mul_one]⟩
  have hf_inj : Function.Injective f := by
    intro ζ1 ζ2 h
    have h' : u0 * ((ζ1 : ℂˣ) : ℂ) = u0 * ((ζ2 : ℂˣ) : ℂ) := by
      simpa [f] using congrArg (fun x : {u : ℂ // u ^ q = z} => (x : ℂ)) h
    have : ((ζ1 : ℂˣ) : ℂ) = ((ζ2 : ℂˣ) : ℂ) := mul_left_cancel₀ hu0ne h'
    exact Subtype.ext (Units.ext this)
  have hf_surj : Function.Surjective f := by
    intro u
    have huq : (u : ℂ) ^ q = z := u.property
    have hune : (u : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.ne_of_gt hq)] at huq
      exact hz huq.symm
    let w : ℂ := (u : ℂ) / u0
    have hw : w ^ q = 1 := by
      dsimp [w]
      rw [div_pow, huq, hu0, div_self hz]
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.ne_of_gt hq)] at hw
      exact zero_ne_one hw
    let ζ : rootsOfUnity q ℂ :=
      ⟨Units.mk0 w hw0,
        (_root_.mem_rootsOfUnity q (Units.mk0 w hw0)).mpr (by
          ext
          simpa [Units.mk0] using hw)⟩
    refine ⟨ζ, ?_⟩
    apply Subtype.ext
    simp [f, ζ, w]
    field_simp [hu0ne]
  let e : rootsOfUnity q ℂ ≃ {u : ℂ // u ^ q = z} :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [← Nat.card_congr e, Complex.card_rootsOfUnity q]


/-- The fibre of the completion over `z ≠ 0` has exactly `q` points. -/
theorem fiber_card
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime m q)
    (z : ℂ) (hz : z ≠ 0) :
    Nat.card {p : SurfaceBar m q // p.base = z} = q := by
  let g : {u : ℂ // u ^ q = z} → {p : SurfaceBar m q // p.base = z} :=
    fun u =>
      ⟨fullMap m q u.val, by
        simpa [SurfaceBar.base, fullMap] using u.property⟩
  have hg_inj : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    apply fullMap_injective m q hq hcop
    exact congrArg (fun p : {p : SurfaceBar m q // p.base = z} => p.val) h
  have hg_surj : Function.Surjective g := by
    intro p
    have hpz : p.val.base = z := p.property
    have hpz0 : p.val.base ≠ 0 := by rw [hpz]; exact hz
    obtain ⟨u, hu⟩ := fullMap_surjective m q hm hq hcop p.val
    refine ⟨⟨u, ?_⟩, ?_⟩
    · have hbase : u ^ q = p.val.base := by
        simpa [SurfaceBar.base, fullMap] using congrArg (fun x : SurfaceBar m q => x.base) hu
      exact hbase.trans hpz
    · apply Subtype.ext
      exact hu
  let e : {u : ℂ // u ^ q = z} ≃ {p : SurfaceBar m q // p.base = z} :=
    Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  rw [← Nat.card_congr e, card_pow_fiber q hq z hz]

/-- The global model is proper: the preimage of a compact set is bounded. -/
theorem isProperMap_fullMap_prod
    (m q : ℕ) (hq : 0 < q) :
    IsProperMap (fun u : ℂ => ((u ^ q, u ^ m) : ℂ × ℂ)) := by
  rw [isProperMap_iff_isCompact_preimage]
  constructor
  · fun_prop
  · intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    let R : ℝ := max M 1
    have hcont : Continuous (fun u : ℂ => ((u ^ q, u ^ m) : ℂ × ℂ)) := by fun_prop
    have hsub :
        (fun u : ℂ => ((u ^ q, u ^ m) : ℂ × ℂ)) ⁻¹' K ⊆ Metric.closedBall 0 R := by
      intro u hu
      have hnorm : ‖((u ^ q, u ^ m) : ℂ × ℂ)‖ ≤ M := hM _ hu
      have hqnorm : ‖u ^ q‖ ≤ M :=
        le_trans (norm_fst_le ((u ^ q, u ^ m) : ℂ × ℂ)) hnorm
      have hpow : ‖u‖ ^ q ≤ M := by
        simpa [norm_pow] using hqnorm
      have hle : ‖u‖ ≤ R := by
        by_cases h1 : ‖u‖ ≤ 1
        · exact le_trans h1 (le_max_right M 1)
        · have h1' : 1 ≤ ‖u‖ := le_of_not_ge h1
          have hq1 : ‖u‖ ^ 1 ≤ ‖u‖ ^ q :=
            pow_le_pow_right₀ h1' (by exact_mod_cast hq)
          have : ‖u‖ ≤ ‖u‖ ^ q := by simpa using hq1
          exact le_trans (le_trans this hpow) (le_max_left M 1)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hle
    exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 R)
      (hK.isClosed.preimage hcont) hsub

/-- The global model is proper. -/
theorem isProperMap_fullMap
    (m q : ℕ) (hq : 0 < q) :
    IsProperMap (fullMap m q) := by
  have hG : IsProperMap (fun u : ℂ => ((u ^ q, u ^ m) : ℂ × ℂ)) :=
    isProperMap_fullMap_prod m q hq
  have hcomp :
      IsProperMap (fun u : ℂ => (fullMap m q u).val) := by
    convert hG using 1
    ext u <;> rfl
  exact isProperMap_of_comp_of_t2 (f := fullMap m q) (g := Subtype.val)
    (fullMap_continuous m q) continuous_subtype_val hcomp

/-- The global model is a homeomorphism onto the completion. -/
theorem fullMap_isHomeomorph
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    IsHomeomorph (fullMap m q) := by
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨fullMap_continuous m q,
      (isProperMap_fullMap m q hq).isClosedMap,
      ⟨fullMap_injective m q hq hcop, fullMap_surjective m q hm hq hcop⟩⟩


/-- The projection is a covering map away from the branch point. -/
theorem projection_isCoveringMapOn
    (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (hcop : Nat.Coprime m q) :
    IsCoveringMapOn (fun p : SurfaceBar m q => p.base) {0}ᶜ := by
  let e : SurfaceBar m q ≃ₜ ℂ :=
    ((fullMap_isHomeomorph m q hm hq hcop).homeomorph (fullMap m q)).symm
  have hpow : IsCoveringMapOn (fun u : ℂ => u ^ q) {0}ᶜ :=
    isCoveringMapOn_npow q (by exact_mod_cast (Nat.ne_of_gt hq))
  have hcomp :
      IsCoveringMapOn (fun p : SurfaceBar m q => (e p) ^ q) {0}ᶜ :=
    hpow.comp_homeomorph e
  convert hcomp using 1
  ext p
  have hp : fullMap m q (e p) = p := e.symm_apply_apply p
  have hbase : (fullMap m q (e p)).base = (e p) ^ q := by
    simpa [SurfaceBar.base] using fullMap_projection m q (e p)
  rw [hp] at hbase
  exact hbase

end

end RiemannCover
