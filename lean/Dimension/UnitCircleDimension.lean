import Mathlib

/-!
# Hausdorff dimension of the unit circle in `ℂ`

This is the geometric half of the `c = 0` calibration for the `(3,2)`
correspondence: the correspondence Julia set at `c = 0` is the unit circle, and
the pressure-zero excess is the fibre dimension.  The arithmetic side lives in
`GlynnDimension.zero_model_pressure_eq_zero` and
`zero_model_simon_formula`; here we prove

`dimH (Metric.sphere (0 : ℂ) 1) = 1`.

The proof uses the parametrization `θ ↦ exp (θ * I)`:

* upper bound: the circle is the 2-Lipschitz image of `[-π, π]`, whose
  Hausdorff dimension is `1`;
* lower bound: the real part of the upper semicircle is `[-1, 1]`, and the real
  part is 1-Lipschitz, so `1 = dimH [-1,1] ≤ dimH (upper semicircle) ≤
  dimH (circle)`.

No `sorry`; the audit is at the bottom.
-/

noncomputable section

open Complex Metric
open scoped ENNReal Topology

set_option autoImplicit false

namespace UnitCircleDimension

/-- The exponential parametrization of the unit circle. -/
private def circle (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

private lemma circle_mem_sphere (θ : ℝ) : circle θ ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_zero_right, circle, Complex.norm_exp_ofReal_mul_I]

private lemma circle_sub (θ φ : ℝ) :
    circle θ - circle φ =
      (((Real.cos θ - Real.cos φ : ℝ) : ℂ) +
        ((Real.sin θ - Real.sin φ : ℝ) : ℂ) * Complex.I) := by
  rw [circle, circle, Complex.exp_mul_I, Complex.exp_mul_I]
  norm_num
  ring

private lemma circle_re (θ : ℝ) : (circle θ).re = Real.cos θ := by
  rw [circle, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

/-- The unit circle in `ℂ` is the image of `[-π, π]` under `θ ↦ exp(iθ)`. -/
private lemma sphere_eq_circle_image :
    Metric.sphere (0 : ℂ) 1 = circle '' Set.Icc (-Real.pi) Real.pi := by
  ext z
  constructor
  · intro hz
    rw [mem_sphere] at hz
    have hz' : ‖z‖ = 1 := by simpa using hz
    refine ⟨z.arg, ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩, ?_⟩
    rw [circle]
    simpa [hz'] using Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨θ, -, rfl⟩
    exact circle_mem_sphere θ

/-- `circle` is 2-Lipschitz. -/
private lemma lipschitz_circle : LipschitzWith 2 circle := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro θ φ
  rw [Real.dist_eq, Complex.dist_eq, circle_sub]
  have hc : |Real.cos θ - Real.cos φ| ≤ |θ - φ| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ φ
  have hs : |Real.sin θ - Real.sin φ| ≤ |θ - φ| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ φ
  calc ‖(((Real.cos θ - Real.cos φ : ℝ) : ℂ) +
        ((Real.sin θ - Real.sin φ : ℝ) : ℂ) * Complex.I)‖
      ≤ ‖(((Real.cos θ - Real.cos φ : ℝ) : ℂ))‖ +
        ‖(((Real.sin θ - Real.sin φ : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = |Real.cos θ - Real.cos φ| + |Real.sin θ - Real.sin φ| := by
        rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        rfl
    _ ≤ |θ - φ| + |θ - φ| := by linarith
    _ = 2 * |θ - φ| := by ring
    _ = (2 : ℝ) * dist θ φ := by rw [Real.dist_eq]

/-- The upper semicircle is a subset of the unit circle. -/
private lemma upper_subset :
    circle '' Set.Icc (0 : ℝ) Real.pi ⊆ Metric.sphere (0 : ℂ) 1 := by
  rintro _ ⟨θ, -, rfl⟩
  exact circle_mem_sphere θ

/-- The real part of the upper semicircle is `[-1, 1]`. -/
private lemma re_upper :
    Complex.re '' (circle '' Set.Icc (0 : ℝ) Real.pi) = Set.Icc (-1 : ℝ) 1 := by
  rw [Set.image_image]
  have hfun : (fun θ : ℝ => Complex.re (circle θ)) = Real.cos := by
    funext θ
    rw [circle_re]
  rw [hfun]
  ext y
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Real.cos_mem_Icc θ
  · intro hy
    rcases Real.surjOn_cos hy with ⟨θ, hθ, hcos⟩
    exact ⟨θ, hθ, hcos⟩

/-- `dimH` of a nondegenerate real interval is `1`. -/
private lemma dimH_Icc_of_lt {a b : ℝ} (h : a < b) :
    dimH (Set.Icc a b) = 1 := by
  have hseg : dimH (segment ℝ a b) = 1 := Real.dimH_segment h.ne
  rwa [segment_eq_Icc h.le] at hseg

/-- The real part is 1-Lipschitz. -/
private lemma lipschitz_re : LipschitzWith 1 (Complex.re : ℂ → ℝ) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro z w
  rw [Complex.dist_eq, Real.dist_eq]
  have h := Complex.abs_re_le_norm (z - w)
  simpa [sub_re] using h

/-- The unit circle in `ℂ` has Hausdorff dimension one. -/
theorem dimH_unitCircle : dimH (Metric.sphere (0 : ℂ) 1) = 1 := by
  let A : Set ℂ := circle '' Set.Icc (0 : ℝ) Real.pi
  have hA_sub : A ⊆ Metric.sphere (0 : ℂ) 1 := upper_subset
  have hre : Complex.re '' A = Set.Icc (-1 : ℝ) 1 := re_upper
  have hIcc : dimH (Set.Icc (-1 : ℝ) 1) = 1 := dimH_Icc_of_lt (by norm_num)
  have hA_ge : 1 ≤ dimH A := by
    calc 1 = dimH (Set.Icc (-1 : ℝ) 1) := hIcc.symm
      _ = dimH (Complex.re '' A) := by rw [hre]
      _ ≤ dimH A := lipschitz_re.dimH_image_le A
  have hsphere_le : dimH (Metric.sphere (0 : ℂ) 1) ≤ 1 := by
    calc dimH (Metric.sphere (0 : ℂ) 1)
        = dimH (circle '' Set.Icc (-Real.pi) Real.pi) := by rw [sphere_eq_circle_image]
      _ ≤ dimH (Set.Icc (-Real.pi) Real.pi) := lipschitz_circle.dimH_image_le _
      _ = 1 := dimH_Icc_of_lt (by linarith [Real.pi_pos])
  exact le_antisymm hsphere_le (le_trans hA_ge (dimH_mono hA_sub))

#print axioms UnitCircleDimension.dimH_unitCircle

end UnitCircleDimension
