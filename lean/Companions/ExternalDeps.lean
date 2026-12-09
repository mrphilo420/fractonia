import Mathlib
import Dimension.GlynnDimension
import Cusp.GlynnCusp
/-!
# External dependencies, as named axioms with citations

This module is the **single place** where inputs that are not proved locally are
declared. Each `axiom` below is an external citation — a published theorem or a
standard result — and none of them is presented as a local proof.

The audit engine classifies any theorem that depends on these axioms as
`CONDITIONAL` (not `VERIFIED`), and prints the exact axiom names. A theorem with
only `[propext, Classical.choice, Quot.sound]` remains `VERIFIED`.

## What is cited, and what is not

* The boundary form `K = frontier K` is **not an axiom**. `GlynnCusp.isClosed_Filled32_cM`
  proves that `K_{c_M}` is closed (from the escape bound and compactness), and
  the boundary form is derived from closedness plus the explicit hypothesis
  `interior (Filled32 cM) = ∅`. The empty-interior input is the open part:
  Siqueira 2025b, Theorem D proves `J = K` but not the boundary form, and
  Remark 2.4 warns that correspondence filled sets can have interior. The
  downstream theorems that need the boundary form take `hint` explicitly.
* `siqueira_connected` — Siqueira 2022, Theorem 2.1: `0 ∈ K_c` implies
  `K_c` connected (the corrected criterion; the critical orbit at `c_M`
  starts at `0`).
* `hurewicz_wallman` — the Hurewicz–Wallman theorem, standard topology.

The L2 rigidity input of the dimension note is **not declared as an axiom**: the
retrospective `book-themes-from-mistakes.md` (§1) records that the finite-union
form was false at `c_M`, and the single-curve form used here is equally unproved.
`L2At cM` therefore enters only as an explicit hypothesis of `dim000_cM`; no
theorem in this module asserts it. The note's actual hypothesis is the
finite-union form L2′, which is still not captured by `L2At`.

`int(K_{c_M}) = ∅` is not a general theorem of Siqueira (2025b Remark 2.2 lists
empty interior as a *polynomial* fact and notes that correspondence filled sets
need not satisfy it). It is also **not** a consequence of the cited `J = K`:
`J = K` identifies the Julia set with the filled set, but does not say that the
filled set has empty interior. At `c_M` empty interior is therefore taken as an
explicit hypothesis `hint : interior (Filled32 cM) = ∅`. The boundary form
`K = frontier K` is derived from `hint` plus the proved closedness of `K` in
`GlynnCusp.isClosed_Filled32_cM`; no axiom asserts empty interior.
-/

namespace ExternalDeps

open GlynnDimension

/-! ## Named external inputs -/

/-- **Siqueira 2022, Theorem 2.1 (general criterion).**  If the critical
point `0` lies in the filled set `K_c` — equivalently, if **some** forward
branch orbit of `0` is bounded — then `K_c` is connected.  This is the
corrected connectedness statement; it is not the false principal-root
criterion. -/
axiom siqueira_connected (c : ℂ) (h0 : (0 : ℂ) ∈ Filled32 c) :
    IsConnected (Filled32 c)

/-- The corrected connectedness criterion, as a named theorem: a filled set
with `0` in it is connected.  This is the formal counterpart of Siqueira 2022,
Theorem 2.1; the hypothesis is “some forward branch orbit of `0` is bounded”,
not the false principal-root condition. -/
theorem connectedness_criterion (c : ℂ) (h0 : (0 : ℂ) ∈ Filled32 c) :
    IsConnected (Filled32 c) :=
  siqueira_connected c h0

/-- **Hurewicz–Wallman.** A subset of `ℂ ≅ ℝ²` with empty interior has small
inductive dimension at most `1`. Standard topology; not in Mathlib. -/
axiom hurewicz_wallman :
    ∀ {A : Set ℂ}, interior A = ∅ → smallInductiveDimension A ≤ 1

/-! ## Instantiated consequences -/

/-- **Boundary form, conditional on empty interior.** `K_{c_M} = frontier K_{c_M}`
follows from the proved closedness of `K_{c_M}` (`GlynnCusp.isClosed_Filled32_cM`)
and the explicit hypothesis `interior (Filled32 cM) = ∅`. The empty-interior
input is the open part; it is not claimed as a citation. -/
theorem siqueira_J_eq_K_boundary_cM (hint : interior (Filled32 cM) = ∅) :
    Filled32 cM = frontier (Filled32 cM) := by
  rw [frontier_eq_closure_inter_closure, GlynnCusp.isClosed_Filled32_cM.closure_eq]
  have h : closure (Filled32 cM)ᶜ = Set.univ := by
    rw [closure_compl, hint, Set.compl_empty]
  rw [h, Set.inter_univ]

/-- **The boundary form is equivalent to empty interior**, since `K_{c_M}` is
closed. This isolates the one remaining open input. -/
theorem boundary_form_iff_interior_empty :
    Filled32 cM = frontier (Filled32 cM) ↔ interior (Filled32 cM) = ∅ := by
  constructor
  · intro h
    rw [h]
    exact interior_frontier GlynnCusp.isClosed_Filled32_cM
  · intro h
    exact siqueira_J_eq_K_boundary_cM h

/-- **Boundary form only.** `G_{c_M} ⊆ frontier K_{c_M}`, conditional on the
empty-interior hypothesis. This is not the paper's Proposition 3.6, which
states `G_{c_M} ⊆ J_{c_M}` using only the cited `J = K`; the paper's weaker
statement follows from `GlynnSet_subset_Filled32` plus `J = K` and does not
need `K = frontier K`. The theorem name is retained for continuity, but its
conclusion is the boundary form. -/
theorem glynn_subset_julia_cM (hint : interior (Filled32 cM) = ∅) :
    GlynnSet cM ⊆ frontier (Filled32 cM) :=
  GlynnSet_subset_Julia (siqueira_J_eq_K_boundary_cM hint)

/-- `K_{c_M}` is connected, from the general Siqueira criterion and the
critical orbit `0 ↦ c_M ↦ c̄_M ↦ c̄_M`. -/
theorem filled32_connected_cM : IsConnected (Filled32 cM) :=
  siqueira_connected cM GlynnCusp.zero_mem_Filled32

/-- `int(K_{c_M}) = ∅`, taken as the explicit hypothesis. This is the open
empty-interior input, not a consequence of the cited `J = K`. -/
theorem interior_filled32_cM_empty (hint : interior (Filled32 cM) = ∅) :
    interior (Filled32 cM) = ∅ := hint

/-- `int(G_{c_M}) = ∅`, from the empty-interior hypothesis. -/
theorem glynn_interior_empty_cM (hint : interior (Filled32 cM) = ∅) :
    interior (GlynnSet cM) = ∅ :=
  GlynnSet_interior_empty (interior_filled32_cM_empty hint)

/-- `ind(G_{c_M}) ≤ 1`, from Hurewicz–Wallman and the empty-interior
hypothesis. -/
theorem glynn_ind_le_one_cM (hint : interior (Filled32 cM) = ∅) :
    smallInductiveDimension (GlynnSet cM) ≤ 1 :=
  GlynnSet_ind_le_one hurewicz_wallman (interior_filled32_cM_empty hint)

/-- **DIM-000 at `c_M`**, with the L2 input taken as an explicit hypothesis
`hl2 : L2At cM` — there is no L2 axiom. Conditional on the no-curve theorem
`hno`. The `hge` argument is supplied by `DimLowerBound.one_le_dimH_filled32_cM`,
which formally derives `dimH ≥ 1` from cited connectedness and two distinct
points of `Filled32 cM`; it remains an explicit argument to keep this module
free of that dependency. -/
theorem dim000_cM
    (hl2 : L2At cM)
    (hno : ¬ ∃ γ : ℝ → ℂ, ContDiff ℝ ⊤ γ ∧ Filled32 cM ⊆ Set.range γ)
    (hge : (1 : ENNReal) ≤ dimH (Filled32 cM)) :
    (1 : ENNReal) < dimH (Filled32 cM) := by
  by_contra hle
  have hdim : dimH (Filled32 cM) = 1 := le_antisymm (le_of_not_gt hle) hge
  exact hno (hl2 hdim)

end ExternalDeps

#print axioms ExternalDeps.siqueira_J_eq_K_boundary_cM
#print axioms ExternalDeps.boundary_form_iff_interior_empty
#print axioms ExternalDeps.glynn_subset_julia_cM
#print axioms ExternalDeps.connectedness_criterion
#print axioms ExternalDeps.filled32_connected_cM
#print axioms ExternalDeps.interior_filled32_cM_empty
#print axioms ExternalDeps.glynn_interior_empty_cM
#print axioms ExternalDeps.glynn_ind_le_one_cM
#print axioms ExternalDeps.dim000_cM
