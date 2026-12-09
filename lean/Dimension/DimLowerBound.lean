import Mathlib
import Dimension.GlynnDimension
import Companions.ExternalDeps
import Cusp.GlynnCusp
/-!
# `dim_H ≥ 1` for a nontrivial connected subset of `ℂ`

Formalization of §4 of `hand-proofs.md`. If `s ⊆ ℂ` is preconnected and
contains two distinct points, then one of the coordinate projections separates
them; that projection is Lipschitz and sends `s` to a preconnected subset of
`ℝ`, which by the intermediate value theorem contains a nondegenerate segment.
Lipschitz maps do not increase Hausdorff dimension, and
`Real.dimH_segment` evaluates the segment.

The general lemma uses standard axioms only. The specialization to
`Filled32 cM` additionally uses `ExternalDeps.siqueira_connected` (the
general criterion), so it is CONDITIONAL, not VERIFIED.
-/

namespace DimLowerBound

open MeasureTheory Set Complex GlynnDimension

/-- A nontrivial preconnected subset of `ℂ` has Hausdorff dimension at least 1. -/
theorem one_le_dimH_of_isPreconnected {s : Set ℂ} (hs : IsPreconnected s) {a b : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : (1 : ENNReal) ≤ dimH s := by
  by_cases hre : a.re = b.re
  · have him : a.im ≠ b.im := by
      intro h
      exact hab (Complex.ext hre h)
    let f : ℂ → ℝ := fun z => z.im
    have hf_ne : f a ≠ f b := him
    have hf_cont : ContinuousOn f s := Complex.continuous_im.continuousOn
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [f, dist_eq_norm] using Complex.abs_im_le_norm (x - y)
    have hseg : segment ℝ (f a) (f b) ⊆ f '' s := by
      by_cases hle : f a ≤ f b
      · rw [segment_eq_Icc hle]
        exact hs.intermediate_value ha hb hf_cont
      · rw [segment_symm ℝ, segment_eq_Icc (le_of_not_ge hle)]
        exact hs.intermediate_value hb ha hf_cont
    calc
      (1 : ENNReal) = dimH (segment ℝ (f a) (f b)) := (Real.dimH_segment hf_ne).symm
      _ ≤ dimH (f '' s) := dimH_mono hseg
      _ ≤ dimH s := hf_lip.dimH_image_le s
  · let f : ℂ → ℝ := fun z => z.re
    have hf_ne : f a ≠ f b := hre
    have hf_cont : ContinuousOn f s := Complex.continuous_re.continuousOn
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [f, dist_eq_norm] using Complex.abs_re_le_norm (x - y)
    have hseg : segment ℝ (f a) (f b) ⊆ f '' s := by
      by_cases hle : f a ≤ f b
      · rw [segment_eq_Icc hle]
        exact hs.intermediate_value ha hb hf_cont
      · rw [segment_symm ℝ, segment_eq_Icc (le_of_not_ge hle)]
        exact hs.intermediate_value hb ha hf_cont
    calc
      (1 : ENNReal) = dimH (segment ℝ (f a) (f b)) := (Real.dimH_segment hf_ne).symm
      _ ≤ dimH (f '' s) := dimH_mono hseg
      _ ≤ dimH s := hf_lip.dimH_image_le s

/-- The filled set at `c_M` has Hausdorff dimension at least 1. CONDITIONAL:
uses the cited connectedness of `Filled32 cM`. -/
theorem one_le_dimH_filled32_cM : (1 : ENNReal) ≤ dimH (Filled32 cM) := by
  have h0cM : (0 : ℂ) ≠ cM := by
    intro h
    have hc := GlynnCusp.cM_cube
    rw [← h] at hc
    norm_num at hc
  exact one_le_dimH_of_isPreconnected ExternalDeps.filled32_connected_cM.isPreconnected
    GlynnCusp.zero_mem_Filled32 GlynnCusp.cM_mem_Filled32 h0cM

#print axioms DimLowerBound.one_le_dimH_of_isPreconnected
#print axioms DimLowerBound.one_le_dimH_filled32_cM

end DimLowerBound
