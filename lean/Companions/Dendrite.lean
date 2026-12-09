import Mathlib

/-!
# Dendrite intersection theorem

This file reproves the topological fact used in the three-petal collision attack:
in a dendrite, the intersection of two connected subsets is connected whenever it
is nonempty.  The proof shape follows Nadler, *Continuum Theory*, Theorem 10.10,
and the formalization in
`formal-papers/PaperLib/Topology/Connected/Dendrite.lean`
(PaperLib, `IsDendrite.isPreconnected_inter`); the presentation here is adapted
to Mathlib's `IsPreconnected`, `Path`, and `connectedComponentIn` API.

The structure `IsDendrite` below records the two standard properties used by the
argument: unique arcs between distinct points, and the Peano property that any
two points of an open connected set are joined by an arc inside that set.

The proof below is an adaptation of the PaperLib proof of
`IsDendrite.isPreconnected_inter`; the connected-component partition argument
follows that proof closely, with Mathlib API substitutions.  No code is copied
verbatim.
-/

open Set Function Topology

namespace Fractonia.Topology

variable {X : Type*} [TopologicalSpace X]

/-- `A` is the image of an injective path from `x` to `y`. -/
def IsArcBetween (A : Set X) (x y : X) : Prop :=
  ∃ γ : Path x y, Function.Injective (γ : unitInterval → X) ∧ A = Set.range γ

/-- A compact, connected, locally connected, locally path-connected Hausdorff
space with unique arcs between distinct points and the Peano arc property.

The `arcInOpenConnected` field is the Peano arc-existence property: in the
PaperLib formalization it is derived from `IsPeanoContinuum`; here it is taken
as part of the dendrite structure, so the theorems below reprove the
intersection argument without re-proving the Peano extraction. -/
structure IsDendrite (X : Type*) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  connected : ConnectedSpace X
  t2 : T2Space X
  locallyConnected : LocallyConnectedSpace X
  locallyPathConnected : LocallyPathConnectedSpace X
  uniqueArc : ∀ x y : X, x ≠ y → ∃! A : Set X, IsArcBetween A x y
  arcInOpenConnected : ∀ {U : Set X}, IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ A : Set X, IsArcBetween A x y ∧ A ⊆ U

/-- A continuum: nonempty, compact, connected. -/
def IsContinuum (K : Set X) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ IsConnected K

namespace IsDendrite

/-- Arc-convexity: a preconnected subset of a dendrite contains the arc between
any two of its points. -/
theorem subset_of_isArcBetween_of_isPreconnected (hX : Fractonia.Topology.IsDendrite X) {K A : Set X} {x y : X}
    (hK : IsPreconnected K) (hxK : x ∈ K) (hyK : y ∈ K)
    (hA : IsArcBetween A x y) : A ⊆ K := by
  intro z hzA
  by_contra hzK
  have hLocallyConnected : LocallyConnectedSpace X := hX.locallyConnected
  have hT2 : T2Space X := hX.t2
  have hzx : z ≠ x := by rintro rfl; exact hzK hxK
  have hzy : z ≠ y := by rintro rfl; exact hzK hyK
  have hxy : x ≠ y := by
    rintro rfl
    rcases hA with ⟨γ, hγ, -⟩
    have h01 : (0 : unitInterval) = 1 := hγ (by rw [γ.source, γ.target])
    exact zero_ne_one h01
  let Ω : Set X := connectedComponentIn ({z}ᶜ) x
  have hΩ_open : IsOpen Ω := isClosed_singleton.isOpen_compl.connectedComponentIn
  have hΩ_conn : IsConnected Ω := isConnected_connectedComponentIn_iff.mpr hzx.symm
  have hxΩ : x ∈ Ω := mem_connectedComponentIn hzx.symm
  have hy_notΩ : y ∉ Ω := by
    intro hyΩ
    obtain ⟨B, hB, hBΩ⟩ := hX.arcInOpenConnected (U := Ω) hΩ_open hΩ_conn x hxΩ y hyΩ hxy
    obtain ⟨A₀, hA₀, huniq⟩ := hX.uniqueArc x y hxy
    have hBA : B = A := (huniq B hB).trans (huniq A hA).symm
    have hzB : z ∈ B := by rw [hBA]; exact hzA
    exact (connectedComponentIn_subset ({z}ᶜ) x (hBΩ hzB)) rfl
  let V : Set X := ({z}ᶜ : Set X) \ Ω
  have hV_eq : V = ⋃ w ∈ V, connectedComponentIn ({z}ᶜ) w := by
    ext u
    simp only [V, mem_sdiff, mem_iUnion, exists_prop]
    refine ⟨fun hu => ⟨u, hu, mem_connectedComponentIn hu.1⟩, ?_⟩
    rintro ⟨w, hw, huw⟩
    refine ⟨connectedComponentIn_subset ({z}ᶜ) w huw, fun huΩ => hw.2 ?_⟩
    dsimp only [Ω] at huΩ ⊢
    rw [connectedComponentIn_eq huΩ, ← connectedComponentIn_eq huw]
    exact mem_connectedComponentIn hw.1
  have hV_open : IsOpen V := by
    rw [hV_eq]
    exact isOpen_biUnion fun w _ => isClosed_singleton.isOpen_compl.connectedComponentIn
  have hdisj : Disjoint Ω V := by
    rw [Set.disjoint_left]
    intro w hwΩ hwV
    exact hwV.2 hwΩ
  have hcover : K ⊆ Ω ∪ V := by
    intro w hwK
    have hwz : w ∈ ({z}ᶜ : Set X) := by
      intro hwz
      exact hzK (hwz ▸ hwK)
    by_cases hwΩ : w ∈ Ω
    · exact Or.inl hwΩ
    · exact Or.inr ⟨hwz, hwΩ⟩
  have hKU : (K ∩ Ω).Nonempty := ⟨x, hxK, hxΩ⟩
  have hKV : (K ∩ V).Nonempty := ⟨y, hyK, hzy.symm, hy_notΩ⟩
  have hKsubΩ : K ⊆ Ω :=
    hK.subset_left_of_subset_union hΩ_open hV_open hdisj hcover hKU
  exact hKV.elim fun w hw => hw.2.2 (hKsubΩ hw.1)

/-- The intersection of two preconnected subsets of a dendrite is preconnected. -/
theorem isPreconnected_inter (hX : Fractonia.Topology.IsDendrite X) {A B : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) :
    IsPreconnected (A ∩ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]
    exact isPreconnected_empty
  · refine IsPathConnected.isConnected ⟨x₀, hx₀, fun y hy => ?_⟩ |>.isPreconnected
    by_cases hyx : y = x₀
    · subst hyx
      exact JoinedIn.refl hx₀
    · have hxy : x₀ ≠ y := Ne.symm hyx
      obtain ⟨A₀, hA₀, -⟩ := hX.uniqueArc x₀ y hxy
      have hsubA : A₀ ⊆ A :=
        hX.subset_of_isArcBetween_of_isPreconnected hA hx₀.1 hy.1 hA₀
      have hsubB : A₀ ⊆ B :=
        hX.subset_of_isArcBetween_of_isPreconnected hB hx₀.2 hy.2 hA₀
      rcases hA₀ with ⟨γ, -, hA₀eq⟩
      refine ⟨γ, fun t => ?_⟩
      exact ⟨hsubA (by rw [hA₀eq]; exact mem_range_self t),
        hsubB (by rw [hA₀eq]; exact mem_range_self t)⟩

/-- The intersection of two connected subsets of a dendrite is connected when
nonempty. -/
theorem isConnected_inter (hX : Fractonia.Topology.IsDendrite X) {A B : Set X}
    (hA : IsConnected A) (hB : IsConnected B) (hne : (A ∩ B).Nonempty) :
    IsConnected (A ∩ B) :=
  ⟨hne, hX.isPreconnected_inter hA.isPreconnected hB.isPreconnected⟩

/-- The intersection of two continua in a dendrite is a continuum when nonempty. -/
theorem isContinuum_inter (hX : Fractonia.Topology.IsDendrite X) {A B : Set X}
    (hA : IsContinuum A) (hB : IsContinuum B) (hne : (A ∩ B).Nonempty) :
    IsContinuum (A ∩ B) := by
  have hT2 : T2Space X := hX.t2
  exact ⟨hne, hA.2.1.inter_right hB.2.1.isClosed,
    hX.isConnected_inter hA.2.2 hB.2.2 hne⟩

end IsDendrite

end Fractonia.Topology
