import Mathlib

/-!
# The Julia symmetry inherited by the two-sheet surface

For the quadratic family `f_c(z) = z^2 + c`, the filled Julia set is

  K_c = { z : the orbit z, f_c z, f_c^2 z, ... is bounded }.

Because `f_c(-z) = f_c(z)`, the orbit of `-z` is the orbit of `z` after one
step.  Hence `K_c = -K_c`.  Since `J_c = ∂K_c`, the Julia set is also
symmetric: `J_c = -J_c`.

This is the dynamical reason both sheets of the two-sheet surface
`z = ±√(w-c)` show the same Julia set.

Status: PROVED (kernel-checked, standard axioms only).
-/

set_option autoImplicit false

namespace JuliaSymmetry

open Complex

/-- The filled Julia set of `z ↦ z^2 + c`. -/
def JuliaFilled (c : ℂ) : Set ℂ :=
  {z | ∃ M : ℝ, ∀ n : ℕ, ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ ≤ M}

/-- The Julia set, as the boundary of the filled set. -/
def JuliaSet (c : ℂ) : Set ℂ := frontier (JuliaFilled c)

/-- Boundedness of an orbit is unchanged by dropping the first point. -/
theorem orbitBounded_tail (f : ℂ → ℂ) (z : ℂ) :
    (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] (f z)‖ ≤ M) ↔
      (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M ‖z‖, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have h : f^[n + 1] z = f^[n] (f z) := Function.iterate_succ_apply f n z
      rw [h]
      exact le_trans (hM n) (le_max_left M ‖z‖)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => hM (n + 1)⟩

/-- The filled Julia set is symmetric under `z ↦ -z`. -/
theorem juliaFilled_neg (c z : ℂ) :
    -z ∈ JuliaFilled c ↔ z ∈ JuliaFilled c := by
  unfold JuliaFilled
  let f : ℂ → ℂ := fun x => x ^ 2 + c
  have hf : f (-z) = f z := by dsimp [f]; ring
  have htail_neg := (orbitBounded_tail f (-z)).symm
  have htail_z := orbitBounded_tail f z
  have hsame :
      (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] (f (-z))‖ ≤ M) ↔
        (∃ M : ℝ, ∀ n : ℕ, ‖f^[n] (f z)‖ ≤ M) := by
    rw [hf]
  exact htail_neg.trans (hsame.trans htail_z)

/-- The filled Julia set is equal to its reflection. -/
theorem juliaFilled_eq_neg (c : ℂ) :
    JuliaFilled c = (Homeomorph.neg ℂ) '' JuliaFilled c := by
  ext z
  constructor
  · intro hz
    exact ⟨-z, (juliaFilled_neg c z).mpr hz, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using (juliaFilled_neg c w).mpr hw

/-- The Julia set is symmetric under `z ↦ -z`. -/
theorem juliaSet_neg (c z : ℂ) :
    -z ∈ JuliaSet c ↔ z ∈ JuliaSet c := by
  unfold JuliaSet
  have hK := juliaFilled_eq_neg c
  have hfront :
      (Homeomorph.neg ℂ) '' frontier (JuliaFilled c) = frontier (JuliaFilled c) := by
    have h := (Homeomorph.neg ℂ).image_frontier (JuliaFilled c)
    rw [show (Homeomorph.neg ℂ) '' JuliaFilled c = JuliaFilled c from hK.symm] at h
    exact h
  constructor
  · intro hz
    have : -z ∈ (Homeomorph.neg ℂ) '' frontier (JuliaFilled c) := by
      rw [hfront]; exact hz
    rcases this with ⟨w, hw, hwz⟩
    have hwz' : w = z := by simpa using hwz
    simpa [hwz'] using hw
  · intro hz
    have : z ∈ (Homeomorph.neg ℂ) '' frontier (JuliaFilled c) := by
      rw [hfront]; exact hz
    rcases this with ⟨w, hw, hwz⟩
    have hwz' : w = -z := by simpa using congrArg Neg.neg hwz
    simpa [hwz'] using hw


/-- The escape radius `max 3 ‖c‖` for `z ↦ z^2 + c`. -/
noncomputable def escapeRadius (c : ℂ) : ℝ := max 3 ‖c‖

/-- Above the escape radius, one step grows the modulus by at least `1`. -/
theorem one_step_growth (c w : ℂ) (h : escapeRadius c < ‖w‖) :
    ‖w‖ + 1 ≤ ‖(fun z : ℂ => z ^ 2 + c) w‖ := by
  have h3 : (3 : ℝ) < ‖w‖ := lt_of_le_of_lt (le_max_left 3 ‖c‖) h
  have hc : ‖c‖ < ‖w‖ := lt_of_le_of_lt (le_max_right 3 ‖c‖) h
  have hnorm : ‖w ^ 2 + c‖ ≥ ‖w‖ ^ 2 - ‖c‖ := by
    have h1 : ‖w ^ 2 + c‖ ≥ ‖w ^ 2‖ - ‖c‖ := by
      have := norm_sub_le (w ^ 2 + c) c
      have hsub : (w ^ 2 + c) - c = w ^ 2 := by ring
      rw [hsub] at this
      linarith
    simpa [norm_pow] using h1
  have hdiff : ‖w‖ ^ 2 - ‖c‖ ≥ ‖w‖ ^ 2 - ‖w‖ := by linarith
  have hquad : ‖w‖ ^ 2 - ‖w‖ ≥ ‖w‖ + 1 := by nlinarith [h3]
  linarith

/-- Above the escape radius, the `n`-th iterate grows by at least `n`. -/
theorem iterate_growth (c z : ℂ) (h : escapeRadius c < ‖z‖) :
    ∀ n : ℕ, ‖z‖ + n ≤ ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hz : escapeRadius c < ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ := by
        have : (n : ℝ) ≥ 0 := by positivity
        linarith [ih]
      have hstep := one_step_growth c ((fun x : ℂ => x ^ 2 + c)^[n] z) hz
      rw [Function.iterate_succ_apply']
      push_cast
      linarith

/-- The filled set is the intersection of the sublevel sets of the iterates
at the escape radius. -/
theorem JuliaFilled_eq_iInter (c : ℂ) :
    JuliaFilled c = ⋂ n, {z : ℂ |
      ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ ≤ escapeRadius c} := by
  ext z
  constructor
  · rintro ⟨M, hM⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro n
    by_contra hn
    have hgt : escapeRadius c < ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ := lt_of_not_ge hn
    obtain ⟨k, hk⟩ := exists_nat_gt (M - ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖)
    have hg := iterate_growth c ((fun x : ℂ => x ^ 2 + c)^[n] z) hgt k
    have hbound := hM (n + k)
    have hiter : (fun x : ℂ => x ^ 2 + c)^[n + k] z =
        (fun x : ℂ => x ^ 2 + c)^[k] ((fun x : ℂ => x ^ 2 + c)^[n] z) := by
      rw [Nat.add_comm n k, Function.iterate_add_apply]
    rw [hiter] at hbound
    have hk' : ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ + k > M := by
      have : (k : ℝ) > M - ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ := by
        exact_mod_cast hk
      linarith
    linarith
  · intro hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz
    exact ⟨escapeRadius c, hz⟩

/-- The filled Julia set of `z ↦ z^2 + c` is compact. -/
theorem isCompact_JuliaFilled (c : ℂ) : IsCompact (JuliaFilled c) := by
  rw [JuliaFilled_eq_iInter]
  let R : ℝ := escapeRadius c
  have hclosed : IsClosed (⋂ n, {z : ℂ |
      ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ ≤ R}) := by
    apply isClosed_iInter
    intro n
    exact isClosed_le (by fun_prop) continuous_const
  have hbounded : Bornology.IsBounded (⋂ n, {z : ℂ |
      ‖(fun x : ℂ => x ^ 2 + c)^[n] z‖ ≤ R}) := by
    apply Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R))
    intro z hz
    have h0 := (Set.mem_iInter.mp hz) 0
    simp only [Set.mem_ofPred_eq, Function.iterate_zero] at h0
    simpa [Metric.mem_closedBall, dist_eq_norm] using h0
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩

#print axioms JuliaSymmetry.isCompact_JuliaFilled


/-- The filled set is completely invariant under one step: the preimage of
`K_c` under `z ↦ z^2 + c` is `K_c`. -/
theorem JuliaFilled_preimage (c : ℂ) :
    (fun z : ℂ => z ^ 2 + c) ⁻¹' JuliaFilled c = JuliaFilled c := by
  ext z
  exact orbitBounded_tail (fun x : ℂ => x ^ 2 + c) z

#print axioms JuliaSymmetry.JuliaFilled_preimage

end JuliaSymmetry
