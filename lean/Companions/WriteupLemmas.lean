import Mathlib
import Core.GlynnDisks

/-!
# Lemmas from the (3,2) writeup at `c = -1/5`

This module formalizes the analytic core of the writeup's Theorem 5
(`disk_subset_GPq`), the fixed-point identity of Proposition 3, and the
differentiability/derivative estimates for the principal cube-then-root map

  `glynnMapPq 3 2 c z = c + (z^3)^(1/2)`.

The numeric hypotheses of the final theorem are exactly the inequalities
certified by an Arb/python-flint interval computation at 200 bits.  They are
kept as explicit arguments, not as axioms, so the module depends only on the
standard axioms.

No `sorry`; the audit is at the bottom.
-/

set_option autoImplicit false

namespace WriteupLemmas

open Complex GlynnDisks

noncomputable section

/-! ## The principal square root and the fixed-point identity -/

/-- If `w^2 = W` and `Re w > 0`, then `w` is the principal square root of `W`.
The principal root is the unique square root with nonnegative real part. -/
lemma sqrt_eq_of_sq {w W : ℂ} (hw : w ^ 2 = W) (hre : 0 < w.re) :
    w = W ^ ((1 : ℂ) / 2) := by
  set S := W ^ ((1 : ℂ) / 2) with hS
  have hS2 : S ^ 2 = W := by
    rw [hS]
    have h := Complex.cpow_nat_mul W 2 ((1 : ℂ) / 2)
    norm_num at h
    exact h.symm
  have hSre : 0 ≤ S.re := by
    rw [hS, show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hfac : (w - S) * (w + S) = 0 := by
    have h : w ^ 2 - S ^ 2 = 0 := by rw [hw, hS2]; ring
    linear_combination h
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre' : w.re = -S.re := by
      have := congrArg Complex.re h
      simp at this
      linarith
    linarith

/-- **Proposition 3 (fixed point).**  If `(z - c)^2 = z^3` and
`Re (z - c) > 0`, then `R(z) = z`. -/
lemma glynnMapPq_eq_of_sq {c z w : ℂ} (h : w ^ 2 = z ^ 3) (hre : 0 < w.re)
    (hwc : w = z - c) : glynnMapPq 3 2 c z = z := by
  subst hwc
  have hs := sqrt_eq_of_sq h hre
  change c + (z ^ 3) ^ ((1 : ℂ) / 2) = z
  rw [← hs]
  ring

/-! ## Differentiability and the derivative -/

/-- On the set where `Im (z^3) > 0`, the principal root of `z^3` is
holomorphic, so the cube-then-root map is complex differentiable. -/
lemma differentiableAt_glynnMapPq (c z : ℂ) (hz : 0 < (z ^ 3).im) :
    DifferentiableAt ℂ (glynnMapPq 3 2 c) z := by
  have hz' : z ^ 3 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    linarith
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ 3) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w ^ ((1 : ℂ) / 2)) (z ^ 3) :=
    DifferentiableAt.cpow_const differentiableAt_id hz'
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 3) ^ ((1 : ℂ) / 2)) z := by
    have := h2.comp z h1
    simpa only [Function.comp_def] using this
  have h4 : DifferentiableAt ℂ (fun w : ℂ => c + (w ^ 3) ^ ((1 : ℂ) / 2)) z :=
    h3.const_add c
  change DifferentiableAt ℂ (fun w : ℂ => c + (w ^ 3) ^ ((1 : ℂ) / 2)) z
  exact h4

/-- The derivative of the cube-then-root map on the slit plane. -/
lemma deriv_glynnMapPq (c z : ℂ) (hz : z ^ 3 ∈ Complex.slitPlane) :
    deriv (glynnMapPq 3 2 c) z =
      ((1 : ℂ) / 2) * (z ^ 3) ^ ((1 : ℂ) / 2 - 1) * (3 * z ^ 2) := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
    simpa using (hasDerivAt_pow 3 z)
  have h2 : HasDerivAt (fun w : ℂ => w ^ ((1 : ℂ) / 2))
      (((1 : ℂ) / 2) * (z ^ 3) ^ ((1 : ℂ) / 2 - 1)) (z ^ 3) := by
    simpa using (HasDerivAt.cpow_const (hasDerivAt_id (z ^ 3)) hz)
  have h3 := (h2.comp z h1).const_add c
  have h4 : (fun w : ℂ => c + (w ^ 3) ^ ((1 : ℂ) / 2)) = glynnMapPq 3 2 c := by
    ext w; rfl
  rw [← h4]
  simpa only [Function.comp_def] using h3.deriv

/-- The derivative has norm `(3/2) sqrt |z|` on the slit plane. -/
lemma norm_deriv_glynnMapPq (c z : ℂ) (hz : z ^ 3 ∈ Complex.slitPlane) :
    ‖deriv (glynnMapPq 3 2 c) z‖ = (3 / 2) * Real.sqrt ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [deriv_glynnMapPq c z hz]
  have hexp : ((1 : ℂ) / 2 - 1) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hexp, norm_mul, norm_mul, norm_div, Complex.norm_cpow_real]
  simp only [norm_one, norm_ofNat, norm_mul, norm_pow]
  have h3 : (‖z‖ ^ 3 : ℝ) ^ (-1 / 2 : ℝ) = ‖z‖ ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ‖z‖ 3, ← Real.rpow_mul hzpos.le]
    norm_num
  rw [h3]
  have h2 : ‖z‖ ^ (-3 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ) = ‖z‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hzpos]
    norm_num
  calc
    1 / 2 * ‖z‖ ^ (-3 / 2 : ℝ) * (3 * ‖z‖ ^ (2 : ℕ))
        = (3 / 2) * (‖z‖ ^ (-3 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)) := by ring
    _ = (3 / 2) * ‖z‖ ^ (1 / 2 : ℝ) := by rw [h2]
    _ = (3 / 2) * Real.sqrt ‖z‖ := by rw [Real.sqrt_eq_rpow]

/-! ## The box and modulus bounds for the disk -/

/-- If `z0` lies in the rational box `[-0.1624,-0.1623] x [0.0618,0.0619]`,
then every point of `D(z0,1/20)` has real part in `[-0.2124,-0.1123]`. -/
lemma re_mem_of_disk {z0 z : ℂ}
    (hx1 : -(1624 / 10000 : ℝ) ≤ z0.re) (hx2 : z0.re ≤ -(1623 / 10000 : ℝ))
    (hz : ‖z - z0‖ ≤ 1 / 20) :
    -(2124 / 10000 : ℝ) ≤ z.re ∧ z.re ≤ -(1123 / 10000 : ℝ) := by
  have h := Complex.abs_re_le_norm (z - z0)
  have h' : |(z - z0).re| ≤ (1 / 20 : ℝ) := le_trans h hz
  rcases abs_le.mp h' with ⟨hlo, hhi⟩
  have hzre : z.re = z0.re + (z - z0).re := by simp
  constructor <;> rw [hzre] <;> linarith

/-- The same box gives `Im z ∈ [0.0118,0.1119]`. -/
lemma im_mem_of_disk {z0 z : ℂ}
    (hy1 : (618 / 10000 : ℝ) ≤ z0.im) (hy2 : z0.im ≤ (619 / 10000 : ℝ))
    (hz : ‖z - z0‖ ≤ 1 / 20) :
    (118 / 10000 : ℝ) ≤ z.im ∧ z.im ≤ (1119 / 10000 : ℝ) := by
  have h := Complex.abs_im_le_norm (z - z0)
  have h' : |(z - z0).im| ≤ (1 / 20 : ℝ) := le_trans h hz
  rcases abs_le.mp h' with ⟨hlo, hhi⟩
  have hzim : z.im = z0.im + (z - z0).im := by simp
  constructor <;> rw [hzim] <;> linarith

/-- In the box `x ∈ [-0.2124,-0.1123]`, `y ∈ [0.0118,0.1119]`, the cube has
positive imaginary part.  This is the algebraic cut-avoidance step. -/
lemma im_cube_pos_of_box {x y : ℝ}
    (hx2 : x ≤ -(1123 / 10000 : ℝ))
    (hy1 : (118 / 10000 : ℝ) ≤ y) (hy2 : y ≤ (1119 / 10000 : ℝ)) :
    0 < ((x + y * I) ^ 3).im := by
  have him : ((x + y * I) ^ 3).im = 3 * x ^ 2 * y - y ^ 3 := by
    simp [pow_succ]
    ring
  rw [him]
  have hy : 0 < y := by linarith
  have h3 : 0 < 3 * x ^ 2 - y ^ 2 := by nlinarith
  nlinarith [mul_pos hy h3]

/-- The disk `D(z0,1/20)` avoids the cut: `Im (z^3) > 0` on it. -/
lemma im_cube_pos_of_disk {z0 z : ℂ}
    (hx1 : -(1624 / 10000 : ℝ) ≤ z0.re) (hx2 : z0.re ≤ -(1623 / 10000 : ℝ))
    (hy1 : (618 / 10000 : ℝ) ≤ z0.im) (hy2 : z0.im ≤ (619 / 10000 : ℝ))
    (hz : ‖z - z0‖ ≤ 1 / 20) :
    0 < (z ^ 3).im := by
  have hx := re_mem_of_disk hx1 hx2 hz
  have hy := im_mem_of_disk hy1 hy2 hz
  have hz' : z = z.re + z.im * I := by
    apply Complex.ext <;> simp
  rw [hz']
  exact im_cube_pos_of_box hx.2 hy.1 hy.2

/-- The triangle inequality gives `|z| ≤ 0.224` on `D(z0,1/20)` when
`|z0| ≤ 0.1738`. -/
lemma norm_le_of_disk {z0 z : ℂ}
    (hz0 : ‖z0‖ ≤ (1738 / 10000 : ℝ)) (hz : ‖z - z0‖ ≤ 1 / 20) :
    ‖z‖ ≤ (224 / 1000 : ℝ) := by
  have h1 : z = (z - z0) + z0 := by ring
  rw [h1]
  have h2 : ‖(z - z0) + z0‖ ≤ ‖z - z0‖ + ‖z0‖ := norm_add_le _ _
  linarith

/-! ## Theorem 5: the disk inclusion -/

/-- **Theorem 5, general form.**  If `z0` is a fixed point of the cube-then-root
map, the disk `D(z0, r)` stays where `Im (z^3) > 0` (so the principal root is
holomorphic), and `|z| ≤ R` there, then the disk lies in `GPq 3 2 c` as soon as
`(3/2) sqrt R ≤ C ≤ 1`.

The hypotheses `hIm`, `hR`, `hC` are the Arb-certified inequalities of
`certificates/verify_writeup.py`; `hcubic` and `hre` are the algebraic
fixed-point data. -/
theorem disk_subset_GPq_of_bounds
    (c z0 : ℂ) (r R C : ℝ)
    (hr : 0 ≤ r)
    (hcubic : (z0 - c) ^ 2 = z0 ^ 3) (hre : 0 < (z0 - c).re)
    (hIm : ∀ z : ℂ, ‖z - z0‖ ≤ r → 0 < (z ^ 3).im)
    (hR : ∀ z : ℂ, ‖z - z0‖ ≤ r → ‖z‖ ≤ R)
    (hC : (3 / 2) * Real.sqrt R ≤ C) (hC1 : C ≤ 1) :
    Metric.closedBall z0 r ⊆ GPq 3 2 c := by
  have hfix : glynnMapPq 3 2 c z0 = z0 :=
    glynnMapPq_eq_of_sq hcubic hre rfl
  apply GPq_ball_of_deriv_bound 3 2 c z0 r C hr hfix
  · intro z hz
    have hz' : ‖z - z0‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact differentiableAt_glynnMapPq c z (hIm z hz')
  · intro z hz
    have hz' : ‖z - z0‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz3 : z ^ 3 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      linarith [hIm z hz']
    rw [norm_deriv_glynnMapPq c z hz3]
    have hRz := hR z hz'
    have hs : Real.sqrt ‖z‖ ≤ Real.sqrt R := Real.sqrt_le_sqrt hRz
    nlinarith [hC, hs]
  · exact hC1

/-- **Theorem 5 at `c = -1/5`.**  The rational box for `z0` and the norm bound
are the only numeric inputs; the cut-avoidance and the modulus bound on the
disk are derived from them. -/
theorem disk_subset_GPq_concrete
    (z0 : ℂ)
    (hcubic : (z0 - (-1 / 5 : ℂ)) ^ 2 = z0 ^ 3)
    (hre : 0 < (z0 - (-1 / 5 : ℂ)).re)
    (hx1 : -(1624 / 10000 : ℝ) ≤ z0.re) (hx2 : z0.re ≤ -(1623 / 10000 : ℝ))
    (hy1 : (618 / 10000 : ℝ) ≤ z0.im) (hy2 : z0.im ≤ (619 / 10000 : ℝ))
    (hz0 : ‖z0‖ ≤ (1738 / 10000 : ℝ)) :
    Metric.closedBall z0 (1 / 20) ⊆ GPq 3 2 (-1 / 5 : ℂ) := by
  apply disk_subset_GPq_of_bounds (-1 / 5 : ℂ) z0 (1 / 20) (224 / 1000) (71 / 100)
  · norm_num
  · exact hcubic
  · exact hre
  · intro z hz
    have hz' : ‖z - z0‖ ≤ 1 / 20 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact im_cube_pos_of_disk hx1 hx2 hy1 hy2 hz'
  · intro z hz
    have hz' : ‖z - z0‖ ≤ 1 / 20 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact norm_le_of_disk hz0 hz'
  · have h : Real.sqrt (224 / 1000 : ℝ) ≤ (4733 / 10000 : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    nlinarith
  · norm_num

end

end WriteupLemmas

#print axioms WriteupLemmas.sqrt_eq_of_sq
#print axioms WriteupLemmas.glynnMapPq_eq_of_sq
#print axioms WriteupLemmas.differentiableAt_glynnMapPq
#print axioms WriteupLemmas.deriv_glynnMapPq
#print axioms WriteupLemmas.norm_deriv_glynnMapPq
#print axioms WriteupLemmas.disk_subset_GPq_of_bounds
#print axioms WriteupLemmas.disk_subset_GPq_concrete

#print axioms WriteupLemmas.re_mem_of_disk
#print axioms WriteupLemmas.im_mem_of_disk
#print axioms WriteupLemmas.im_cube_pos_of_box
#print axioms WriteupLemmas.im_cube_pos_of_disk
#print axioms WriteupLemmas.norm_le_of_disk
