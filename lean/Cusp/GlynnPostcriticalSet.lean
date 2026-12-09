import Mathlib
import Dimension.GlynnDimension
import Cusp.GlynnCusp
import Cusp.GlynnPostcritical
/-!
# The bounded postcritical set at `c_M`

The critical point `0` has the bounded forward orbit
`0 ↦ c_M ↦ c̄_M ↦ c̄_M`. The **bounded postcritical set** is the set of
points lying on a bounded forward orbit of `0`. At `c_M` it is exactly the
three-point set `{0, c_M, c̄_M}`. This is the finite postcritical set required
by the McMullen / geometric-finiteness hypothesis.

The inclusion into the three-point set is
`GlynnPostcritical.forward_orbit_trichotomy`; the reverse inclusion is the
explicit orbit. The intersection with the filled set is the same three-point
set because all three points lie in `Filled32 cM`.
-/

namespace GlynnPostcriticalSet

open Complex GlynnDimension

/-- The bounded postcritical set: points on a bounded forward orbit of `0`. -/
def BoundedPostcritical (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = 0 ∧ (∀ n, Branch32 c (u n) (u (n + 1))) ∧
        (∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) ∧ ∃ n, u n = z}

/-- The explicit bounded orbit `0 ↦ c_M ↦ c̄_M ↦ c̄_M`. -/
noncomputable def postOrbit : ℕ → ℂ
  | 0 => 0
  | 1 => cM
  | _ + 2 => cMfixed

@[simp] lemma postOrbit_zero : postOrbit 0 = 0 := rfl
@[simp] lemma postOrbit_one : postOrbit 1 = cM := rfl
@[simp] lemma postOrbit_two : postOrbit 2 = cMfixed := rfl
lemma postOrbit_add_two (n : ℕ) : postOrbit (n + 2) = cMfixed := rfl

/-- The first step is forced: the only child of `0` is `c_M`. -/
lemma branch_zero {w : ℂ} (h : Branch32 cM 0 w) : w = cM := by
  unfold Branch32 at h
  have h' : (w - cM) ^ 2 = 0 := by simpa using h
  exact sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by norm_num)).mp h')

/-- The explicit orbit is an orbit of the correspondence. -/
lemma postOrbit_isOrbit : ∀ n, Branch32 cM (postOrbit n) (postOrbit (n + 1)) := by
  intro n
  match n with
  | 0 => simp [Branch32, postOrbit]
  | 1 =>
      simp [Branch32, postOrbit_one, postOrbit_two,
        GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cM_cube]
  | k + 2 =>
      simp [Branch32, postOrbit_add_two,
        GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cMfixed_cube]

/-- The explicit orbit is bounded by its largest modulus, `3`. -/
lemma postOrbit_bounded : ∃ R : ℝ, ∀ n, ‖postOrbit n‖ ≤ R := by
  refine ⟨3, ?_⟩
  intro n
  match n with
  | 0 => simp
  | 1 => simp [GlynnLogZero.norm_cM]
  | k + 2 => simp [postOrbit_add_two, GlynnLogZero.norm_cMfixed]

/-- Every point of the explicit orbit lies in the filled set. -/
lemma postOrbit_mem_Filled32 (n : ℕ) : postOrbit n ∈ Filled32 cM := by
  match n with
  | 0 => simpa using GlynnCusp.zero_mem_Filled32
  | 1 => simpa using GlynnCusp.cM_mem_Filled32
  | k + 2 => simpa [postOrbit_add_two] using GlynnCusp.cMfixed_mem_Filled32

/-- The bounded postcritical set is contained in `{0, c_M, c̄_M}`. -/
theorem boundedPostcritical_subset :
    BoundedPostcritical cM ⊆ ({0, cM, cMfixed} : Set ℂ) := by
  rintro z ⟨u, h0, hb, ⟨R, hR⟩, n, rfl⟩
  rcases GlynnPostcritical.forward_orbit_trichotomy h0 hb R hR n with h | h | h <;>
    simp [h]

/-- The three-point set is contained in the bounded postcritical set. -/
theorem three_subset_boundedPostcritical :
    ({0, cM, cMfixed} : Set ℂ) ⊆ BoundedPostcritical cM := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨postOrbit, rfl, postOrbit_isOrbit, postOrbit_bounded, 0, rfl⟩
  · exact ⟨postOrbit, rfl, postOrbit_isOrbit, postOrbit_bounded, 1, rfl⟩
  · exact ⟨postOrbit, rfl, postOrbit_isOrbit, postOrbit_bounded, 2, rfl⟩

/-- **The bounded postcritical set at `c_M` is `{0, c_M, c̄_M}`.** -/
theorem boundedPostcritical_eq :
    BoundedPostcritical cM = ({0, cM, cMfixed} : Set ℂ) :=
  Set.Subset.antisymm boundedPostcritical_subset three_subset_boundedPostcritical

/-- The bounded postcritical set is finite. -/
theorem boundedPostcritical_finite : (BoundedPostcritical cM).Finite := by
  rw [boundedPostcritical_eq]
  exact (Set.finite_singleton cMfixed).insert cM |>.insert 0

/-! ## Strict preperiodicity of the critical orbit -/

/-- The escaping sibling has squared modulus `63`, hence modulus `3√7 > 4`. -/
lemma norm_e_sq : ‖GlynnPostcritical.e‖ ^ 2 = 63 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [GlynnPostcritical.e]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  nlinarith

lemma four_le_norm_e : 4 ≤ ‖GlynnPostcritical.e‖ := by
  have h := norm_e_sq
  nlinarith [norm_nonneg (GlynnPostcritical.e)]

/-- Once an orbit reaches the escaping sibling `e`, it stays outside the
radius-`4` disk and never returns to `0`. -/
lemma norm_ge_four_of_hit_e {u : ℕ → ℂ}
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1)))
    {k j : ℕ} (hk : u k = GlynnPostcritical.e) (hkj : k ≤ j) :
    4 ≤ ‖u j‖ := by
  induction j, hkj using Nat.le_induction with
  | base => simpa [hk] using four_le_norm_e
  | succ j _ ih =>
      have hstep := GlynnCusp.escape_branch ih (hb j)
      linarith

/-- From time `2` on, an orbit of `0` is either at the fixed point `c̄_M` or
has already hit the escaping sibling `e`. -/
lemma hit_e_or_fixed {u : ℕ → ℂ} (h0 : u 0 = 0)
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1))) :
    ∀ n, 2 ≤ n → u n = cMfixed ∨ ∃ k ≤ n, u k = GlynnPostcritical.e := by
  have h1 : u 1 = cM := by
    have hb0 : Branch32 cM 0 (u 1) := by simpa [h0] using hb 0
    exact branch_zero hb0
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      rcases GlynnPostcritical.branch_roots (Or.inl h1) (hb 1) with h | h
      · left; exact h
      · right; exact ⟨2, le_rfl, h⟩
  | succ n _ ih =>
      rcases ih with h | ⟨k, hk, hke⟩
      · rcases GlynnPostcritical.branch_roots (Or.inr h) (hb n) with h' | h'
        · left; exact h'
        · right; exact ⟨n + 1, le_rfl, h'⟩
      · right; exact ⟨k, Nat.le_succ_of_le hk, hke⟩

/-- **No forward orbit of `0` returns to `0`.** The critical orbit at `c_M`
is strictly preperiodic. -/
theorem no_return_to_zero {u : ℕ → ℂ} (h0 : u 0 = 0)
    (hb : ∀ n, Branch32 cM (u n) (u (n + 1))) :
    ∀ n, 0 < n → u n ≠ 0 := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hb0 : Branch32 cM 0 (u 1) := by simpa [h0] using hb 0
    rw [branch_zero hb0]
    exact GlynnLogZero.cM_ne_zero
  · rcases hit_e_or_fixed h0 hb n hn2 with h | ⟨k, hk, hke⟩
    · rw [h]
      exact GlynnLogZero.cMfixed_ne_zero
    · have h4 : 4 ≤ ‖u n‖ := norm_ge_four_of_hit_e hb hke hk
      intro hzero
      rw [hzero, norm_zero] at h4
      norm_num at h4

/-- **The critical orbit is strictly preperiodic to the fixed point.** -/
theorem critical_orbit_strictly_preperiodic :
    Branch32 cM 0 cM ∧ Branch32 cM cM cMfixed ∧ Branch32 cM cMfixed cMfixed ∧
    (∀ u : ℕ → ℂ, u 0 = 0 → (∀ n, Branch32 cM (u n) (u (n + 1))) →
      ∀ n, 0 < n → u n ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Branch32]
  · rw [Branch32, GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cM_cube]
  · rw [Branch32, GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cMfixed_cube]
  · intro u h0 hb n hn
    exact no_return_to_zero h0 hb n hn

/-- The multiplier at the fixed point has squared modulus `27/4`. -/
lemma norm_cMmult_sq : ‖cMmult‖ ^ 2 = 27 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cMmult]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  nlinarith

/-- **The fixed point is repelling:** its multiplier has modulus
`3√3/2 > 1`. -/
theorem cMmult_gt_one : 1 < ‖cMmult‖ := by
  have h := norm_cMmult_sq
  nlinarith [norm_nonneg cMmult]

/-- The bounded postcritical set inside the filled set is the same three-point
set: all three points are in `Filled32 cM`. -/
theorem boundedPostcritical_inter_filled :
    BoundedPostcritical cM ∩ Filled32 cM = ({0, cM, cMfixed} : Set ℂ) := by
  rw [boundedPostcritical_eq]
  ext z
  constructor
  · rintro ⟨hz, _⟩
    exact hz
  · intro hz
    refine ⟨hz, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact GlynnCusp.zero_mem_Filled32
    · exact GlynnCusp.cM_mem_Filled32
    · exact GlynnCusp.cMfixed_mem_Filled32

/-! ## Lemma 5.2 and Corollary 7.5 at `c_M` -/

/-- A path `z ⇝ 0` cannot start at a child `z` of `0`: it would close a forward
orbit of `0` back to `0`. -/
lemma no_path_back {z : ℂ} (hz : Branch32 cM 0 z) {u : ℕ → ℂ} {n : ℕ}
    (h0 : u 0 = z) (hb : ∀ k < n, Branch32 cM (u k) (u (k + 1))) (hn : u n = 0) :
    False := by
  let v : ℕ → ℂ := fun k =>
    if k = 0 then 0 else if k ≤ n + 1 then u (k - 1) else postOrbit (k - (n + 1))
  have ev : ∀ k, v k = if k = 0 then 0 else if k ≤ n + 1 then u (k - 1)
      else postOrbit (k - (n + 1)) := fun k => rfl
  have hv0 : v 0 = 0 := by rw [ev]; simp
  have hvb : ∀ k, Branch32 cM (v k) (v (k + 1)) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : v 1 = z := by rw [ev]; simp [h0]
      rw [hv0, h1]; exact hz
    · by_cases hk1 : k ≤ n
      · have e1 : v k = u (k - 1) := by
          rw [ev, if_neg hk0, if_pos (by omega)]
        have e2 : v (k + 1) = u k := by
          rw [ev, if_neg (by omega), if_pos (by omega)]
          congr 1
        rw [e1, e2]
        have h := hb (k - 1) (by omega)
        have e3 : k - 1 + 1 = k := by omega
        rwa [e3] at h
      · by_cases hk2 : k = n + 1
        · subst hk2
          have e1 : v (n + 1) = 0 := by
            rw [ev, if_neg (by omega), if_pos (le_refl _)]
            simpa using hn
          have e2 : v (n + 1 + 1) = cM := by
            rw [ev, if_neg (by omega), if_neg (by omega)]
            have : n + 1 + 1 - (n + 1) = 1 := by omega
            rw [this]; rfl
          rw [e1, e2]
          have := postOrbit_isOrbit 0
          simpa using this
        · have e1 : v k = postOrbit (k - (n + 1)) := by
            rw [ev, if_neg hk0, if_neg (by omega)]
          have e2 : v (k + 1) = postOrbit (k - (n + 1) + 1) := by
            rw [ev, if_neg (by omega), if_neg (by omega)]
            congr 1
            omega
          rw [e1, e2]
          exact postOrbit_isOrbit _
  have hne := no_return_to_zero hv0 hvb (n + 1) (by omega)
  apply hne
  rw [ev, if_neg (by omega), if_pos (le_refl _)]
  simpa using hn

/-- **Lemma 5.2.** `c_M ∉ Q`, the backward orbit of `0`. -/
theorem cM_not_mem_PreimageZero : cM ∉ PreimageZero cM := by
  rintro ⟨u, n, h0, hb, hn⟩
  exact no_path_back (z := cM) (by simp [Branch32]) h0 hb hn

/-- `c̄_M ∉ Q` as well. -/
theorem cMfixed_not_mem_PreimageZero : cMfixed ∉ PreimageZero cM := by
  intro h
  apply cM_not_mem_PreimageZero
  refine PreimageZero_backward_invariant h ?_
  rw [Branch32, GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cM_cube]

theorem cM_mem_TargetSet : cM ∈ TargetSet cM :=
  ⟨0, GlynnCusp.zero_mem_Filled32, by simp [Branch32]⟩

theorem cMfixed_mem_TargetSet : cMfixed ∈ TargetSet cM :=
  ⟨cM, GlynnCusp.cM_mem_Filled32, by
    rw [Branch32, GlynnCusp.cMfixed_sub_cM_sq, GlynnCusp.cM_cube]⟩

theorem cM_ne_cMfixed : cM ≠ cMfixed := by
  intro h
  have := GlynnCusp.cMfixed_sub_cM_sq
  rw [← h, sub_self] at this
  norm_num at this

/-- **Corollary 7.5.** The planar collision set `K^w ∩ (2c - K^w)` contains the
two distinct points `c_M` and `c̄_M`. -/
theorem target_collision_nontrivial_cM :
    cM ∈ TargetSet cM ∩ {w | 2 * cM - w ∈ TargetSet cM} ∧
    cMfixed ∈ TargetSet cM ∩ {w | 2 * cM - w ∈ TargetSet cM} ∧ cM ≠ cMfixed :=
  ⟨⟨cM_mem_TargetSet, (mem_TargetSet_reflect cM cM).mpr cM_mem_TargetSet⟩,
   ⟨cMfixed_mem_TargetSet, (mem_TargetSet_reflect cM cMfixed).mpr cMfixed_mem_TargetSet⟩,
   cM_ne_cMfixed⟩

#print axioms GlynnPostcriticalSet.no_path_back
#print axioms GlynnPostcriticalSet.cM_not_mem_PreimageZero
#print axioms GlynnPostcriticalSet.cMfixed_not_mem_PreimageZero
#print axioms GlynnPostcriticalSet.cM_mem_TargetSet
#print axioms GlynnPostcriticalSet.cMfixed_mem_TargetSet
#print axioms GlynnPostcriticalSet.cM_ne_cMfixed
#print axioms GlynnPostcriticalSet.target_collision_nontrivial_cM
#print axioms GlynnPostcriticalSet.boundedPostcritical_eq
#print axioms GlynnPostcriticalSet.boundedPostcritical_finite
#print axioms GlynnPostcriticalSet.boundedPostcritical_inter_filled
#print axioms GlynnPostcriticalSet.no_return_to_zero
#print axioms GlynnPostcriticalSet.critical_orbit_strictly_preperiodic
#print axioms GlynnPostcriticalSet.cMmult_gt_one

end GlynnPostcriticalSet
