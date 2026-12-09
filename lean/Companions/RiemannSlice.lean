import Mathlib

set_option autoImplicit false

/-!
# The 2D graph as the principal slice of the q-sheet Riemann surface

For `p = m/q`, the Riemann surface of `w^q = z^m` has q sheets over the
punctured `z`-plane.  The k-th sheet is the branch

  w_k = r^p * exp (i * (p * t + 2 * pi * p * k)),   z = r * exp (i * t).

Fractonia draws the graph of the real part of `w_k` over the base disk:

  Phi_k(r,t) = (r cos t, r sin t, H (r/R)^p cos (p t + 2 pi p k)).

This file proves the geometric core of the slice statement:

* the orthogonal projection of `Phi_k` to the base plane is `(r cos t, r sin t)`;
* the k = 0 sheet is the principal branch used by the 2D renderer;
* the q-th branch is periodic: `w_{k+q} = w_k` when `p = m/q`.

The connectedness of the punctured cover is formalized in
`RiemannCover.lean`.

Status: PROVED for the projection, principal-slice, periodicity, and
distinct-fiber statements below (kernel-checked, standard axioms only).
PROVED for the connectedness, completion, and local branched cover at
`z = 0` in `RiemannCover.lean`.
-/

namespace RiemannSlice

open Complex Real

noncomputable section

/-- The phase of the k-th branch. -/
def branchAngle (p t : ℝ) (k : ℤ) : ℝ :=
  p * t + 2 * Real.pi * p * k

/-- The k-th branch of `z^p` at `z = r e^{it}`. -/
def branch (p r t : ℝ) (k : ℤ) : ℂ :=
  ((r ^ p : ℝ) : ℂ) * Complex.exp ((branchAngle p t k : ℂ) * Complex.I)

/-- The principal branch, `k = 0`. -/
def principalValue (p r t : ℝ) : ℂ := branch p r t 0

/-- The 3D graph point: base coordinates and the real part of the branch. -/
def graphPoint (p H R : ℝ) (r t : ℝ) (k : ℤ) : ℝ × ℝ × ℝ :=
  (r * Real.cos t, r * Real.sin t,
    H * (r / R) ^ p * Real.cos (branchAngle p t k))

/-- Orthogonal projection to the base plane. -/
def baseProj (x : ℝ × ℝ × ℝ) : ℝ × ℝ := (x.1, x.2.1)

/-- The fixed-`k` sheet as a map from polar coordinates to 3D. -/
def sheet (p H R : ℝ) (k : ℤ) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun q => graphPoint p H R q.1 q.2 k

/-- The projection of the k-th sheet to the base plane. -/
theorem baseProj_sheet (p H R : ℝ) (k : ℤ) (r t : ℝ) :
    baseProj (sheet p H R k (r, t)) = (r * Real.cos t, r * Real.sin t) := rfl


/-- The q-th branch is periodic when `p = m/q`. -/
theorem branch_add_q (m q : ℤ) (hq : q ≠ 0) (r t : ℝ) (k : ℤ) :
    branch ((m : ℝ) / (q : ℝ)) r t (k + q) =
      branch ((m : ℝ) / (q : ℝ)) r t k := by
  unfold branch
  have hangle :
      branchAngle ((m : ℝ) / (q : ℝ)) t (k + q) =
        branchAngle ((m : ℝ) / (q : ℝ)) t k + 2 * Real.pi * (m : ℝ) := by
    unfold branchAngle
    push_cast
    field_simp [hq]
    ring
  rw [hangle]
  have hexp :
      (((branchAngle ((m : ℝ) / (q : ℝ)) t k + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
          Complex.I) =
        ((branchAngle ((m : ℝ) / (q : ℝ)) t k : ℝ) : ℂ) * Complex.I +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


/-- If two branches agree and `r > 0`, then `q` divides the sheet difference. -/
theorem branch_eq_imp_dvd
    (m q : ℤ) (hq : 0 < q) (hcop : m.gcd q = 1)
    (r t : ℝ) (hr : 0 < r) {k l : ℤ}
    (heq : branch ((m : ℝ) / (q : ℝ)) r t k =
      branch ((m : ℝ) / (q : ℝ)) r t l) :
    q ∣ (k - l) := by
  let p : ℝ := (m : ℝ) / (q : ℝ)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hrp : ((r ^ p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hr p).ne'
  have hexp : Complex.exp ((branchAngle p t k : ℂ) * Complex.I) =
      Complex.exp ((branchAngle p t l : ℂ) * Complex.I) := by
    have h := heq
    unfold branch at h
    exact mul_left_cancel₀ hrp h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : branchAngle p t k = branchAngle p t l + n * (2 * Real.pi) := by
    have hzero :
        (((branchAngle p t k - branchAngle p t l - n * (2 * Real.pi)) : ℝ) : ℂ) *
          Complex.I = 0 := by
      have h' :
          ((branchAngle p t k : ℂ) - (branchAngle p t l : ℂ) -
            (n : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I = 0 := by
        rw [sub_mul, sub_mul, hn]
        ring
      simpa using h'
    have hc :
        (((branchAngle p t k - branchAngle p t l - n * (2 * Real.pi)) : ℝ) : ℂ) = 0 := by
      exact (mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero
    have hreal0 : branchAngle p t k - branchAngle p t l - n * (2 * Real.pi) = 0 := by
      exact_mod_cast hc
    linarith
  have hlin : p * ((k - l : ℤ) : ℝ) = (n : ℝ) := by
    have h2 : 2 * Real.pi * p * ((k - l : ℤ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h := hreal
      unfold branchAngle at h
      push_cast at h ⊢
      nlinarith
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi] at h2
    linarith
  have hmul : (m : ℝ) * ((k - l : ℤ) : ℝ) = (n : ℝ) * (q : ℝ) := by
    have h := hlin
    unfold p at h
    field_simp [hqR] at h
    simpa [mul_comm] using h
  have hint : m * (k - l) = n * q := by
    exact_mod_cast hmul
  have hdvd : q ∣ m * (k - l) := ⟨n, by rw [hint]; ring⟩
  have hgcd : q.gcd m = 1 := by
    rw [Int.gcd_comm]
    exact hcop
  have hdvd' : q ∣ (k - l) * m := by
    simpa [mul_comm] using hdvd
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hdvd' hgcd

/-- On `0 <= k,l < q`, equal branches have equal sheet indices. -/
theorem branch_inj_on_range
    (m q : ℤ) (hq : 0 < q) (hcop : m.gcd q = 1)
    (r t : ℝ) (hr : 0 < r) {k l : ℤ}
    (hk0 : 0 ≤ k) (hkq : k < q) (hl0 : 0 ≤ l) (hlq : l < q)
    (heq : branch ((m : ℝ) / (q : ℝ)) r t k =
      branch ((m : ℝ) / (q : ℝ)) r t l) :
    k = l := by
  have hdvd : q ∣ (k - l) :=
    branch_eq_imp_dvd m q hq hcop r t hr heq
  have hmod : (k - l) % q = 0 := (Int.dvd_iff_emod_eq_zero).mp hdvd
  have hEqMod : k % q = l % q :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hmod
  rw [Int.emod_eq_of_lt hk0 hkq, Int.emod_eq_of_lt hl0 hlq] at hEqMod
  exact hEqMod


/-- On `0 <= k,l < q`, the branches agree exactly when the sheet indices agree. -/
theorem branch_eq_iff_of_mem_range
    (m q : ℤ) (hq : 0 < q) (hcop : m.gcd q = 1)
    (r t : ℝ) (hr : 0 < r) {k l : ℤ}
    (hk0 : 0 ≤ k) (hkq : k < q) (hl0 : 0 ≤ l) (hlq : l < q) :
    branch ((m : ℝ) / (q : ℝ)) r t k =
      branch ((m : ℝ) / (q : ℝ)) r t l ↔ k = l := by
  constructor
  · intro heq
    exact branch_inj_on_range m q hq hcop r t hr hk0 hkq hl0 hlq heq
  · rintro rfl
    rfl


/-- The k-th branch has the real part displayed as the height. -/
theorem branch_re (p r t : ℝ) (k : ℤ) :
    (branch p r t k).re =
      r ^ p * Real.cos (branchAngle p t k) := by
  unfold branch
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_ofReal_mul_I_re]

/-- The k-th branch has the imaginary part `r^p sin(...)`. -/
theorem branch_im (p r t : ℝ) (k : ℤ) :
    (branch p r t k).im =
      r ^ p * Real.sin (branchAngle p t k) := by
  unfold branch
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [Complex.exp_ofReal_mul_I_im]

/-- The k = 0 branch is the principal value. -/
theorem branch_zero (p r t : ℝ) : branch p r t 0 = principalValue p r t := by
  rfl

/-- The real part of the principal value is the 2D renderer's first coordinate. -/
theorem principalValue_re (p r t : ℝ) :
    (principalValue p r t).re = r ^ p * Real.cos (p * t) := by
  simpa [principalValue, branchAngle] using branch_re p r t 0

/-- The imaginary part of the principal value is the 2D renderer's second coordinate. -/
theorem principalValue_im (p r t : ℝ) :
    (principalValue p r t).im = r ^ p * Real.sin (p * t) := by
  simpa [principalValue, branchAngle] using branch_im p r t 0

/-- The graph height is `H/R^p` times the real part of the branch, for `r >= 0`. -/
theorem graphPoint_height_eq_branch_re
    (p H R r t : ℝ) (k : ℤ) (hr : 0 ≤ r) (hR : 0 < R) :
    (graphPoint p H R r t k).2.2 =
      (H / R ^ p) * (branch p r t k).re := by
  rw [branch_re]
  unfold graphPoint
  rw [Real.div_rpow hr hR.le]
  field_simp [hR.ne']

/-- The explicit slice statement: the k = 0 sheet projects to the base point,
and its principal value has the 2D renderer's real and imaginary coordinates. -/
theorem principal_slice_coordinates (p H R r t : ℝ) :
    baseProj (sheet p H R 0 (r, t)) = (r * Real.cos t, r * Real.sin t) ∧
      (principalValue p r t).re = r ^ p * Real.cos (p * t) ∧
      (principalValue p r t).im = r ^ p * Real.sin (p * t) := by
  refine ⟨baseProj_sheet p H R 0 r t, ?_, ?_⟩
  · simpa [branchAngle] using principalValue_re p r t
  · simpa [branchAngle] using principalValue_im p r t

/-- The k = 0 sheet height is `H/R^p` times the real part of the principal value. -/
theorem graphPoint_zero_height_eq_principal_re
    (p H R r t : ℝ) (hr : 0 ≤ r) (hR : 0 < R) :
    (graphPoint p H R r t 0).2.2 = (H / R ^ p) * (principalValue p r t).re := by
  simpa [principalValue] using
    graphPoint_height_eq_branch_re p H R r t 0 hr hR

end

end RiemannSlice
