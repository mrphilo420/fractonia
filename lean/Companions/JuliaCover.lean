import Mathlib
import Companions.RiemannCover
/-!
# The Julia two-sheet cover

The Julia Riemann surface in Fractonia is the two-sheet cover

  Σ_c = { (w,z) : z^2 = w - c }

with projection to `w`.  It is the q = 2 ancestor of the Glynn q-sheet cover.

This file proves the properties inherited from the Julia surface:

* the global model `u ↦ (u^2 + c, u)` is a homeomorphism `ℂ ≃ₜ Σ_c`;
* `Σ_c` is connected;
* the projection is a covering map away from the branch point `c`;
* the fibre over `c` is a single point, and the fibre over `w ≠ c` has two points.

The dynamical Julia-set properties (compactness, `J = ∂K`, connectedness iff the
critical orbit is bounded, and `J = -J`) are left as exercises in the atlas,
except for the easy symmetry `K_c = -K_c`, which is proved in
`JuliaSymmetry.lean`.
-/

set_option autoImplicit false

namespace JuliaCover

open Complex

noncomputable section

/-- The two-sheet Julia cover `z^2 = w - c`, with coordinates `(w,z)`. -/
def JuliaSurface (c : ℂ) : Type :=
  {p : ℂ × ℂ // p.2 ^ 2 = p.1 - c}

instance (c : ℂ) : TopologicalSpace (JuliaSurface c) :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // p.2 ^ 2 = p.1 - c})

instance (c : ℂ) : T2Space (JuliaSurface c) :=
  inferInstanceAs (T2Space {p : ℂ × ℂ // p.2 ^ 2 = p.1 - c})

/-- The base coordinate `w`. -/
def JuliaSurface.base {c : ℂ} (p : JuliaSurface c) : ℂ := (p.val : ℂ × ℂ).1

/-- The sheet coordinate `z`. -/
def JuliaSurface.sheet {c : ℂ} (p : JuliaSurface c) : ℂ := (p.val : ℂ × ℂ).2

/-- The global model `u ↦ (u^2 + c, u)`. -/
def juliaMap (c : ℂ) : ℂ → JuliaSurface c :=
  fun u => ⟨(u ^ 2 + c, u), by ring⟩

/-- The model is continuous. -/
theorem juliaMap_continuous (c : ℂ) : Continuous (juliaMap c) := by
  apply Continuous.subtype_mk
  fun_prop

/-- The model is injective; the second coordinate is the parameter. -/
theorem juliaMap_injective (c : ℂ) : Function.Injective (juliaMap c) := by
  intro u v h
  have h2 : (juliaMap c u).val.2 = (juliaMap c v).val.2 :=
    congrArg (fun p : JuliaSurface c => p.val.2) h
  simpa [juliaMap] using h2

/-- The model is surjective: choose `u = z`. -/
theorem juliaMap_surjective (c : ℂ) : Function.Surjective (juliaMap c) := by
  rintro ⟨⟨w, z⟩, hz⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  simp only [juliaMap]
  have hw : w = z ^ 2 + c := by
    rw [← sub_eq_iff_eq_add]
    exact hz.symm
  simp [hw]

/-- The Julia surface is connected. -/
theorem juliaSurface_connected (c : ℂ) : ConnectedSpace (JuliaSurface c) :=
  (juliaMap_surjective c).connectedSpace (juliaMap_continuous c)

/-- The projection to the base is `u^2 + c` in the model. -/
theorem juliaMap_projection (c : ℂ) (u : ℂ) :
    (juliaMap c u).base = u ^ 2 + c := rfl

/-- The model is a homeomorphism; the inverse is the sheet coordinate. -/
theorem juliaMap_isHomeomorph (c : ℂ) : IsHomeomorph (juliaMap c) := by
  refine isHomeomorph_iff_exists_inverse.mpr ⟨juliaMap_continuous c, ?_⟩
  refine ⟨fun p : JuliaSurface c => p.sheet, ?_, ?_, ?_⟩
  · intro u
    simp [juliaMap, JuliaSurface.sheet]
  · intro p
    obtain ⟨⟨w, z⟩, hz⟩ := p
    apply Subtype.ext
    simp only [juliaMap, JuliaSurface.sheet]
    have hw : w = z ^ 2 + c := by
      rw [← sub_eq_iff_eq_add]
      exact hz.symm
    simp [hw]
  · exact continuous_snd.comp continuous_subtype_val

/-- The branch point over `c` is the single point `(c,0)`. -/
theorem fiber_branch (c : ℂ) (p : JuliaSurface c) (hp : p.base = c) :
    p = juliaMap c 0 := by
  obtain ⟨⟨w, z⟩, hz⟩ := p
  have hw : w = c := hp
  subst w
  have hz0 : z ^ 2 = 0 := by simpa using hz
  have hz' : z = 0 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hz0
  subst z
  apply Subtype.ext
  simp [juliaMap]


/-- The fibre over `w ≠ c` has exactly two points. -/
theorem fiber_card (c w : ℂ) (hw : w ≠ c) :
    Nat.card {p : JuliaSurface c // p.base = w} = 2 := by
  have hiff : ∀ u : ℂ, u ^ 2 + c = w ↔ u ^ 2 = w - c := by
    intro u
    constructor <;> intro h
    · rw [← h]; ring
    · rw [h]; ring
  let e₁ : {u : ℂ // u ^ 2 + c = w} ≃ {u : ℂ // u ^ 2 = w - c} :=
    Equiv.subtypeEquivRight hiff
  let g : {u : ℂ // u ^ 2 + c = w} → {p : JuliaSurface c // p.base = w} :=
    fun u =>
      ⟨juliaMap c u.val, by
        simpa [juliaMap_projection] using u.property⟩
  have hg_inj : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    apply juliaMap_injective c
    exact congrArg (fun p : {p : JuliaSurface c // p.base = w} => p.val) h
  have hg_surj : Function.Surjective g := by
    intro p
    have hpw : p.val.base = w := p.property
    obtain ⟨u, hu⟩ := juliaMap_surjective c p.val
    refine ⟨⟨u, ?_⟩, ?_⟩
    · have : (juliaMap c u).base = p.val.base := by rw [hu]
      simpa [juliaMap_projection, hpw] using this
    · apply Subtype.ext
      exact hu
  let e₂ : {u : ℂ // u ^ 2 + c = w} ≃ {p : JuliaSurface c // p.base = w} :=
    Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  calc
    Nat.card {p : JuliaSurface c // p.base = w} = Nat.card {u : ℂ // u ^ 2 + c = w} :=
      Nat.card_congr e₂.symm
    _ = Nat.card {u : ℂ // u ^ 2 = w - c} := Nat.card_congr e₁
    _ = 2 := RiemannCover.card_pow_fiber 2 (by norm_num) (w - c) (sub_ne_zero.mpr hw)

/-- The projection is a covering map away from the branch point `c`. -/
theorem projection_isCoveringMapOn (c : ℂ) :
    IsCoveringMapOn (fun p : JuliaSurface c => p.base) {c}ᶜ := by
  have hpow : IsCoveringMapOn (fun u : ℂ => u ^ 2) {0}ᶜ :=
    isCoveringMapOn_npow 2 (by norm_num : (2 : ℂ) ≠ 0)
  have hshift : (Homeomorph.addRight c).symm ⁻¹' {0}ᶜ = {c}ᶜ := by
    ext z
    simp [Homeomorph.addRight]
  have hcover_shift : IsCoveringMapOn (fun u : ℂ => u ^ 2 + c) {c}ᶜ := by
    have h := hpow.homeomorph_comp (Homeomorph.addRight c)
    simpa [Function.comp_def, hshift] using h
  let e : JuliaSurface c ≃ₜ ℂ :=
    ((juliaMap_isHomeomorph c).homeomorph (juliaMap c)).symm
  have hcover :
      IsCoveringMapOn (fun p : JuliaSurface c => (e p) ^ 2 + c) {c}ᶜ :=
    hcover_shift.comp_homeomorph e
  convert hcover using 1
  ext p
  have hp : juliaMap c (e p) = p := e.symm_apply_apply p
  have hbase : (juliaMap c (e p)).base = (e p) ^ 2 + c :=
    juliaMap_projection c (e p)
  rw [hp] at hbase
  exact hbase


/-- The sheet swap `(w,z) ↦ (w,-z)` on the Julia cover. -/
def sheetSwap (c : ℂ) (p : JuliaSurface c) : JuliaSurface c :=
  ⟨(p.base, -p.sheet), by
    have h : p.sheet ^ 2 = p.base - c := by
      simpa [JuliaSurface.base, JuliaSurface.sheet] using p.property
    simpa [JuliaSurface.base, JuliaSurface.sheet, neg_sq] using h⟩

/-- The sheet swap is an involution. -/
theorem sheetSwap_involutive (c : ℂ) (p : JuliaSurface c) :
    sheetSwap c (sheetSwap c p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · simp [sheetSwap, JuliaSurface.base]
  · simp [sheetSwap, JuliaSurface.sheet]

/-- The fixed points of the sheet swap are exactly the branch point `(c,0)`. -/
theorem sheetSwap_fixed_iff (c : ℂ) (p : JuliaSurface c) :
    sheetSwap c p = p ↔ p = juliaMap c 0 := by
  constructor
  · intro h
    have hz : p.sheet = 0 := by
      have h' := congrArg (fun q : JuliaSurface c => q.sheet) h
      change -p.sheet = p.sheet at h'
      linear_combination (-1/2 : ℂ) * h'
    have hw : p.base = c := by
      have h' : p.sheet ^ 2 = p.base - c := by
        simpa [JuliaSurface.base, JuliaSurface.sheet] using p.property
      rw [hz] at h'
      have h0 : p.base - c = 0 := by simpa using h'.symm
      exact sub_eq_zero.mp h0
    apply Subtype.ext
    apply Prod.ext
    · simpa [JuliaSurface.base, juliaMap] using hw
    · simpa [JuliaSurface.sheet, juliaMap] using hz
  · rintro rfl
    apply Subtype.ext
    apply Prod.ext
    · simp [sheetSwap, JuliaSurface.base, juliaMap]
    · simp [sheetSwap, JuliaSurface.sheet, juliaMap]

#print axioms JuliaCover.sheetSwap_involutive
#print axioms JuliaCover.sheetSwap_fixed_iff

end

end JuliaCover
