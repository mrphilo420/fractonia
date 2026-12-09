import Mathlib
import Core.ZoneOnePQ

/-!
# Voronoi 2-bite reduction and disjoint `2π/p` sectors for `q ≥ 3`

For coprime `p > q ≥ 3`, `c ≠ 0`, and radii `0 ≤ Rin < Rout`, we define the
`(q - 1)`-bite reflection crescent `crescentAll q c Rin Rout` and prove:
* `crescent_wedge_ineq` and `abs_arg_lt_of_wedge`: on the 2-bite crescent,
  `u = (w - c) / (-c)` has `Re u > 0`, `|arg u| < π / q ≤ π / 3`, and
  `‖w - c‖ ≥ (Rout² - Rin²) / (4 ‖c‖ sin(π / q))`;
* `crescentAll_eq_crescentTwo`: all `q - 1` sibling-reflection disks collapse
  to the two adjacent bites `j = 1` and `j = q - 1`;
* `crescent_sibling_escape`: every forward sibling `c + ζ_q^j (w - c)` of
  `w ∈ crescentAll` lies strictly outside `B̄(0, Rout)` (hence escapes `K_{p,q,c}`
  when `Rout ≥ R_esc(‖c‖)`);
* `psiBranch_spec`: `(ψ_m(w))^p = (w - c)^q` for `c ≠ 0`, so each `ψ_m` is a
  genuine `p`-th root of `(w - c)^q`;
* `psiBranch_inj`: for branch indices `m, n < p`, equality
  `ψ_m(w₁) = ψ_n(w₂)` on the crescent forces `m = n` and `w₁ = w₂`
  (the index range is essential: `ψ_{m+p} = ψ_m`);
* `psiBranch_disjoint`: the images of distinct branches on the crescent are
  disjoint, which is the cylinder-disjointness input for the GDMS.

The completed targets have no `sorry`; the 4.36 harness audit prints
`[propext, Classical.choice, Quot.sound]` for every declaration below.
-/

set_option autoImplicit false

namespace VoronoiCrescentPQ

open Complex ZoneOnePQ

/-- Primitive `q`-th root of unity `ζ_q = exp(2πi / q)`. -/
noncomputable def zetaQ (q : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / q : ℝ) * Complex.I)

/-- Center `b_j = c (1 - ζ_q^j)` of the `j`-th sibling-reflection disk. -/
noncomputable def biteCenter (q : ℕ) (c : ℂ) (j : ℕ) : ℂ :=
  c * (1 - zetaQ q ^ j)

/-- The `(q - 1)`-bite reflection crescent `B(0, Rin) \ ⋃_{j=1}^{q-1} B̄(b_j, Rout)`. -/
noncomputable def crescentAll (q : ℕ) (c : ℂ) (Rin Rout : ℝ) : Set ℂ :=
  Metric.ball 0 Rin \ ⋃ j ∈ Finset.Icc 1 (q - 1), Metric.closedBall (biteCenter q c j) Rout

/-- The 2-bite Voronoi crescent `B(0, Rin) \ (B̄(b_1, Rout) ∪ B̄(b_{q-1}, Rout))`. -/
noncomputable def crescentTwo (q : ℕ) (c : ℂ) (Rin Rout : ℝ) : Set ℂ :=
  Metric.ball 0 Rin \
    (Metric.closedBall (biteCenter q c 1) Rout ∪ Metric.closedBall (biteCenter q c (q - 1)) Rout)

/-- The `m`-th inverse branch `ψ_m(w) = ω_p^m γ_0 ((w - c) / (-c))^{q/p}`
for a chosen `p`-th root `γ_0` of `(-c)^q`. -/
noncomputable def psiBranch (p q : ℕ) (c γ0 : ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I) * γ0 *
    (((w - c) / (-c)) ^ ((q : ℂ) / (p : ℂ)))

/-- `(ζ_q)^q = 1` for `q > 0`. -/
lemma zetaQ_pow_eq_one {q : ℕ} (hq : 0 < q) : zetaQ q ^ q = 1 := by
  unfold zetaQ
  rw [← Complex.exp_nat_mul]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show (q : ℂ) * ((2 * Real.pi / q : ℝ) * Complex.I) = 2 * Real.pi * Complex.I by
    push_cast; field_simp [hq0]]
  exact Complex.exp_two_pi_mul_I

/-- `ζ_q^{q-1} = exp(-2πi / q)` for `q > 0`. -/
private lemma zetaQ_pow_sub_one {q : ℕ} (hq : 0 < q) :
    zetaQ q ^ (q - 1) = Complex.exp ((-(2 * Real.pi / q : ℝ)) * Complex.I) := by
  have hmul : zetaQ q ^ (q - 1) * zetaQ q = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hq, zetaQ_pow_eq_one hq]
  have hinv : zetaQ q ^ (q - 1) = (zetaQ q)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [hinv]
  unfold zetaQ
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

/-- Rectangular identity for `‖u - exp(φ i)‖² - ‖u - 1‖²`. -/
private lemma norm_sub_exp_sq_sub_one (u : ℂ) (φ : ℝ) :
    ‖u - Complex.exp (φ * Complex.I)‖ ^ 2 - ‖u - 1‖ ^ 2 =
      2 * u.re * (1 - Real.cos φ) - 2 * u.im * Real.sin φ := by
  have hexp : Complex.exp (φ * Complex.I) = Real.cos φ + Real.sin φ * Complex.I := by
    simpa [mul_comm] using Complex.exp_mul_I (φ : ℂ)
  have hcs := Real.sin_sq_add_cos_sq φ
  simp only [Complex.sq_norm, Complex.normSq_apply, hexp, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  nlinarith

/-- Half-angle form of `‖u - exp(±2θ i)‖² - ‖u - 1‖²`. -/
private lemma norm_sub_exp_two_mul_sq (u : ℂ) (θ : ℝ) :
    ‖u - Complex.exp ((2 * θ : ℝ) * Complex.I)‖ ^ 2 - ‖u - 1‖ ^ 2 =
      4 * Real.sin θ * (u.re * Real.sin θ - u.im * Real.cos θ) := by
  rw [norm_sub_exp_sq_sub_one, Real.cos_two_mul, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq θ
  have h : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  rw [h]
  ring

/-- On the 2-bite crescent (`q ≥ 3`, `0 ≤ Rin < Rout`), `u = (w - c) / (-c)` lies in
the open wedge `|Im u| cos(π/q) < Re u sin(π/q)` and stays bounded away from `0`. -/
theorem crescent_wedge_ineq {q : ℕ} (hq3 : 3 ≤ q) {c w : ℂ} (hc : c ≠ 0)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout)
    (hw : w ∈ crescentTwo q c Rin Rout) :
    let u : ℂ := (w - c) / (-c)
    0 < u.re ∧
      |u.im| * Real.cos (Real.pi / q) < u.re * Real.sin (Real.pi / q) ∧
      (Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ * Real.sin (Real.pi / q)) ≤ ‖w - c‖ := by
  intro u
  have hq : 0 < q := by omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hθ_pos : 0 < Real.pi / q := div_pos Real.pi_pos hq'
  have hθ_le : Real.pi / q ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hq3)
  have hsin_pos : 0 < Real.sin (Real.pi / q) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / q) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hw_in : ‖w‖ < Rin := by simpa [crescentTwo, Metric.mem_ball, dist_zero_right] using hw.1
  have hu1 : ‖u - 1‖ < Rin / ‖c‖ := by
    have heq : u - 1 = w / (-c) := by dsimp [u]; field_simp [hc]; ring
    rw [heq, norm_div, norm_neg]
    exact (div_lt_div_iff_of_pos_right hc_pos).2 hw_in
  have huz : ∀ j, ‖w - biteCenter q c j‖ = ‖c‖ * ‖u - zetaQ q ^ j‖ := fun j ↦ by
    have heq : w - biteCenter q c j = (-c) * (u - zetaQ q ^ j) := by
      dsimp [u, biteCenter]; field_simp [hc]; ring
    rw [heq, norm_mul, norm_neg]
  have hb1 : Rout / ‖c‖ ≤ ‖u - zetaQ q‖ := by
    have hnot : Rout ≤ ‖w - biteCenter q c 1‖ := by
      by_contra hlt
      exact hw.2 (Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm] using (le_of_lt (not_le.mp hlt))))
    rw [huz 1, pow_one] at hnot
    exact (div_le_iff₀' hc_pos).2 hnot
  have hbq : Rout / ‖c‖ ≤ ‖u - zetaQ q ^ (q - 1)‖ := by
    have hnot : Rout ≤ ‖w - biteCenter q c (q - 1)‖ := by
      by_contra hlt
      exact hw.2 (Or.inr (by simpa [Metric.mem_closedBall, dist_eq_norm] using (le_of_lt (not_le.mp hlt))))
    rw [huz (q - 1)] at hnot
    exact (div_le_iff₀' hc_pos).2 hnot
  have hgap : 0 < (Rout ^ 2 - Rin ^ 2) / ‖c‖ ^ 2 :=
    div_pos (by nlinarith) (sq_pos_of_pos hc_pos)
  have hdiff1 : (Rout ^ 2 - Rin ^ 2) / ‖c‖ ^ 2 <
      4 * Real.sin (Real.pi / q) * (u.re * Real.sin (Real.pi / q) - u.im * Real.cos (Real.pi / q)) := by
    have h1 : (Rout / ‖c‖) ^ 2 - (Rin / ‖c‖) ^ 2 < ‖u - zetaQ q‖ ^ 2 - ‖u - 1‖ ^ 2 := by
      have hu1_sq : ‖u - 1‖ ^ 2 < (Rin / ‖c‖) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (u - 1), div_nonneg hRin0 hc_pos.le]) hu1
      have hb1_sq : (Rout / ‖c‖) ^ 2 ≤ ‖u - zetaQ q‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u - zetaQ q), div_nonneg (le_trans hRin0 hio.le) hc_pos.le]) hb1
      linarith
    have h2 : ‖u - zetaQ q‖ ^ 2 - ‖u - 1‖ ^ 2 =
        4 * Real.sin (Real.pi / q) * (u.re * Real.sin (Real.pi / q) - u.im * Real.cos (Real.pi / q)) := by
      simpa [zetaQ, show (2 * (Real.pi / q) : ℝ) = 2 * Real.pi / q by ring] using
        norm_sub_exp_two_mul_sq u (Real.pi / q)
    rw [← h2]
    calc (Rout ^ 2 - Rin ^ 2) / ‖c‖ ^ 2 = (Rout / ‖c‖) ^ 2 - (Rin / ‖c‖) ^ 2 := by ring
      _ < ‖u - zetaQ q‖ ^ 2 - ‖u - 1‖ ^ 2 := h1
  have hdiff2 : (Rout ^ 2 - Rin ^ 2) / ‖c‖ ^ 2 <
      4 * Real.sin (Real.pi / q) * (u.re * Real.sin (Real.pi / q) + u.im * Real.cos (Real.pi / q)) := by
    have h1 : (Rout / ‖c‖) ^ 2 - (Rin / ‖c‖) ^ 2 < ‖u - zetaQ q ^ (q - 1)‖ ^ 2 - ‖u - 1‖ ^ 2 := by
      have hu1_sq : ‖u - 1‖ ^ 2 < (Rin / ‖c‖) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (u - 1), div_nonneg hRin0 hc_pos.le]) hu1
      have hbq_sq : (Rout / ‖c‖) ^ 2 ≤ ‖u - zetaQ q ^ (q - 1)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u - zetaQ q ^ (q - 1)), div_nonneg (le_trans hRin0 hio.le) hc_pos.le]) hbq
      linarith
    have h2 : ‖u - zetaQ q ^ (q - 1)‖ ^ 2 - ‖u - 1‖ ^ 2 =
        4 * Real.sin (Real.pi / q) * (u.re * Real.sin (Real.pi / q) + u.im * Real.cos (Real.pi / q)) := by
      rw [zetaQ_pow_sub_one hq]
      have h := norm_sub_exp_two_mul_sq u (-(Real.pi / q))
      simp only [Real.sin_neg, Real.cos_neg] at h
      have harg : ((2 * -(Real.pi / q) : ℝ) : ℂ) = ((-(2 * Real.pi / q) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg] at h
      simp only [Complex.ofReal_neg] at h ⊢
      rw [h]
      ring
    rw [← h2]
    calc (Rout ^ 2 - Rin ^ 2) / ‖c‖ ^ 2 = (Rout / ‖c‖) ^ 2 - (Rin / ‖c‖) ^ 2 := by ring
      _ < ‖u - zetaQ q ^ (q - 1)‖ ^ 2 - ‖u - 1‖ ^ 2 := h1
  have hre_pos : 0 < u.re := by nlinarith [sq_pos_of_pos hsin_pos]
  have him_lt : |u.im| * Real.cos (Real.pi / q) < u.re * Real.sin (Real.pi / q) := by
    have hpos1 : 0 < u.re * Real.sin (Real.pi / q) - u.im * Real.cos (Real.pi / q) := by nlinarith
    have hpos2 : 0 < u.re * Real.sin (Real.pi / q) + u.im * Real.cos (Real.pi / q) := by nlinarith
    rcases abs_cases u.im with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs]; linarith
    · rw [habs]; linarith
  have hnorm_u : (Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ ^ 2 * Real.sin (Real.pi / q)) ≤ ‖u‖ := by
    have hcs := Real.sin_sq_add_cos_sq (Real.pi / q)
    have hcauchy : (u.re * Real.sin (Real.pi / q) + |u.im| * Real.cos (Real.pi / q)) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hsq_abs : |u.im| ^ 2 = u.im ^ 2 := sq_abs u.im
      nlinarith [sq_nonneg (u.re * Real.cos (Real.pi / q) - |u.im| * Real.sin (Real.pi / q))]
    have hsum_pos : 0 ≤ u.re * Real.sin (Real.pi / q) + |u.im| * Real.cos (Real.pi / q) := by
      nlinarith [abs_nonneg u.im]
    have hle_u : u.re * Real.sin (Real.pi / q) - |u.im| * Real.cos (Real.pi / q) ≤ ‖u‖ := by
      have h1 : u.re * Real.sin (Real.pi / q) + |u.im| * Real.cos (Real.pi / q) ≤ ‖u‖ :=
        (sq_le_sq₀ hsum_pos (norm_nonneg u)).1 hcauchy
      nlinarith [abs_nonneg u.im]
    have hlow : (Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ ^ 2 * Real.sin (Real.pi / q)) <
        u.re * Real.sin (Real.pi / q) - |u.im| * Real.cos (Real.pi / q) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul1 : Rout ^ 2 - Rin ^ 2 <
          4 * Real.sin (Real.pi / q) *
            (u.re * Real.sin (Real.pi / q) - u.im * Real.cos (Real.pi / q)) * ‖c‖ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mp hdiff1
      have hmul2 : Rout ^ 2 - Rin ^ 2 <
          4 * Real.sin (Real.pi / q) *
            (u.re * Real.sin (Real.pi / q) + u.im * Real.cos (Real.pi / q)) * ‖c‖ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mp hdiff2
      rcases abs_cases u.im with ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [habs]; linarith
      · rw [habs]; linarith
    linarith
  have hwc : (Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ * Real.sin (Real.pi / q)) ≤ ‖w - c‖ := by
    have hu_eq : ‖w - c‖ = ‖c‖ * ‖u‖ := by
      have : w - c = (-c) * u := by dsimp [u]; field_simp [hc]
      rw [this, norm_mul, norm_neg]
    rw [hu_eq]
    calc (Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ * Real.sin (Real.pi / q))
        = ‖c‖ * ((Rout ^ 2 - Rin ^ 2) / (4 * ‖c‖ ^ 2 * Real.sin (Real.pi / q))) := by
          field_simp [hc_pos.ne', hsin_pos.ne']
      _ ≤ ‖c‖ * ‖u‖ := mul_le_mul_of_nonneg_left hnorm_u hc_pos.le
  exact ⟨hre_pos, him_lt, hwc⟩

/-- From `Re u > 0` and `|Im u| cos θ < Re u sin θ` (`θ ∈ (0, π/2)`), `|arg u| < θ`. -/
lemma abs_arg_lt_of_wedge {u : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hre : 0 < u.re) (hwedge : |u.im| * Real.cos θ < u.re * Real.sin θ) :
    |Complex.arg u| < θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  have htan_abs : |Real.tan (Complex.arg u)| < Real.tan θ := by
    rw [Complex.tan_arg, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hre]
    rw [div_lt_div_iff₀ hre hcos]
    linarith
  have harg_mem : Complex.arg u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo, ← abs_lt]
    rw [Complex.abs_arg_lt_pi_div_two_iff]
    exact Or.inl hre
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have hneg : -θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [Set.mem_Ioo]
      constructor <;> linarith
    have hlt : Real.tan (-θ) < Real.tan (Complex.arg u) := by
      rw [Real.tan_neg]
      linarith [(abs_lt.mp htan_abs).1]
    exact (Real.strictMonoOn_tan.lt_iff_lt hneg harg_mem).mp hlt
  · have hθmem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [Set.mem_Ioo]
      exact ⟨by linarith, hθpi⟩
    exact (Real.strictMonoOn_tan.lt_iff_lt harg_mem hθmem).mp (abs_lt.mp htan_abs).2

/-- Voronoi 2-bite identity: excising all `q - 1` sibling-reflection disks equals
excising only the two adjacent disks `j = 1` and `j = q - 1`. -/
theorem crescentAll_eq_crescentTwo {q : ℕ} (hq3 : 3 ≤ q) (c : ℂ) (hc : c ≠ 0)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout) :
    crescentAll q c Rin Rout = crescentTwo q c Rin Rout := by
  ext w
  refine ⟨fun hw ↦ ⟨hw.1, fun h2 ↦ hw.2 ?_⟩, fun hw ↦ ⟨hw.1, fun hall ↦ hw.2 ?_⟩⟩
  · rcases h2 with h1 | hq1
    · exact Set.mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h1⟩
    · exact Set.mem_iUnion₂.mpr ⟨q - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hq1⟩
  · rcases Set.mem_iUnion₂.mp hall with ⟨j, hj, hmem⟩
    have hj_ge : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_le : j ≤ q - 1 := (Finset.mem_Icc.mp hj).2
    by_cases hj1 : j = 1
    · subst hj1; exact Or.inl hmem
    by_cases hjq : j = q - 1
    · subst hjq; exact Or.inr hmem
    exfalso
    let u : ℂ := (w - c) / (-c)
    obtain ⟨hre, hwedge, _⟩ := crescent_wedge_ineq hq3 hc hRin0 hio hw
    have hq : 0 < q := by omega
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hu_ne : u ≠ 0 := by
      intro h0
      have hre' : 0 < u.re := hre
      rw [h0] at hre'
      simp at hre'
    let θ : ℝ := Complex.arg u
    have hθ_lt : |θ| < Real.pi / q :=
      abs_arg_lt_of_wedge (div_pos Real.pi_pos hq')
        (lt_of_le_of_lt
          (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
            (show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3))
          (by linarith [Real.pi_pos])) hre hwedge
    have hpolar : u = (‖u‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I u).symm
    have hnorm_formula : ∀ α : ℝ,
        ‖u - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
          ‖u‖ ^ 2 + 1 - 2 * ‖u‖ * Real.cos (α - θ) := fun α ↦ by
      have h1 := norm_sub_exp_sq_sub_one u α
      have h2 : ‖u - 1‖ ^ 2 = ‖u‖ ^ 2 + 1 - 2 * u.re := by
        rw [norm_sub_sq_real]
        have hinner : inner ℝ u (1 : ℂ) = u.re := by
          rw [Complex.inner]; simp
        rw [hinner, norm_one]; ring
      have hre : u.re = ‖u‖ * Real.cos θ := by
        rw [hpolar, Complex.exp_mul_I, Complex.mul_re]
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have him : u.im = ‖u‖ * Real.sin θ := by
        rw [hpolar, Complex.exp_mul_I, Complex.mul_im]
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [h2, hre, him] at h1
      have hcos : Real.cos (α - θ) = Real.cos θ * Real.cos α + Real.sin θ * Real.sin α := by
        rw [Real.cos_sub]; ring
      rw [hcos]
      linarith
    have hcos_le : Real.cos (2 * Real.pi * j / q - θ) ≤ Real.cos (2 * Real.pi / q - |θ|) := by
      have h1 : 2 * Real.pi / q - |θ| ∈ Set.Icc 0 Real.pi := by
        refine ⟨?_, ?_⟩
        · have h2 : Real.pi / q < 2 * Real.pi / q := by
            have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
            rw [div_lt_div_iff_of_pos_right hqpos]
            nlinarith [Real.pi_pos]
          linarith [hθ_lt, h2]
        · have h2piq : 2 * Real.pi / q ≤ 2 * Real.pi / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num)
              (show (3 : ℝ) ≤ q by exact_mod_cast hq3)
          have h2pi3 : 2 * Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
          have habs : 0 ≤ |θ| := abs_nonneg θ
          linarith
      have h_le2 : 2 ≤ j := by omega
      have h_leq : j ≤ q - 2 := by omega
      have h2pi_j : (2 : ℝ) * Real.pi * 2 / q ≤ 2 * Real.pi * j / q := by
        gcongr; exact_mod_cast h_le2
      have h2pi_q : 2 * Real.pi * j / q ≤ 2 * Real.pi * (q - 2) / q := by
        have hq2 : 2 ≤ q := by omega
        have h_leq_real : (j : ℝ) ≤ (q : ℝ) - 2 := by
          have h : (j : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by exact_mod_cast h_leq
          simpa [Nat.cast_sub hq2] using h
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
        rw [div_le_div_iff_of_pos_right hqpos]
        nlinarith [h_leq_real, Real.pi_pos]
      have hleft : 2 * Real.pi / q - |θ| ≤ 2 * Real.pi * j / q - θ := by
        have hj : (2 : ℝ) ≤ j := by exact_mod_cast h_le2
        have hpiq_pos : 0 < Real.pi / q := div_pos Real.pi_pos hq'
        have htheta_upper : θ < Real.pi / q := (abs_lt.mp hθ_lt).2
        have hleft_upper : 2 * Real.pi / q - |θ| ≤ 2 * Real.pi / q := by
          linarith [abs_nonneg θ]
        have hright_lower : 3 * Real.pi / q < 2 * Real.pi * j / q - θ := by
          have h4 : 4 * Real.pi / q ≤ 2 * Real.pi * j / q := by
            have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
            rw [div_le_div_iff_of_pos_right hqpos]
            nlinarith [hj, Real.pi_pos]
          have htheta_neg : -(Real.pi / q) < -θ := by linarith [htheta_upper]
          have h4' : 4 * Real.pi / q - Real.pi / q = 3 * Real.pi / q := by
            field_simp [hq'.ne']; ring
          linarith [h4, htheta_neg, h4']
        have h2lt3 : 2 * Real.pi / q < 3 * Real.pi / q := by
          have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
          rw [div_lt_div_iff_of_pos_right hqpos]
          nlinarith [Real.pi_pos]
        linarith [hleft_upper, hright_lower, h2lt3]
      by_cases hpi : 2 * Real.pi * j / q - θ ≤ Real.pi
      · exact Real.strictAntiOn_cos.antitoneOn h1 ⟨by linarith [h1.1], hpi⟩ hleft
      · have hpi' : Real.pi < 2 * Real.pi * j / q - θ := not_le.mp hpi
        rw [← Real.cos_two_pi_sub (2 * Real.pi * j / q - θ)]
        have hmem2 : 2 * Real.pi - (2 * Real.pi * j / q - θ) ∈ Set.Icc 0 Real.pi := by
          have hsub_q : 2 * Real.pi * (q - 2 : ℝ) / q = 2 * Real.pi - 4 * Real.pi / q := by
            field_simp [hq'.ne']; ring
          have hge : 4 * Real.pi / q ≤ 2 * Real.pi - 2 * Real.pi * j / q := by
            linarith [hsub_q, h2pi_q]
          have hθ_lower : -(Real.pi / q) < θ := (abs_lt.mp hθ_lt).1
          have hpiq_pos : 0 < Real.pi / q := div_pos Real.pi_pos hq'
          refine ⟨?_, by linarith⟩
          have hgoal : 2 * Real.pi - (2 * Real.pi * j / q - θ) =
              2 * Real.pi - 2 * Real.pi * j / q + θ := by ring
          rw [hgoal]
          have h3 : 0 < 3 * (Real.pi / q) := by linarith
          have h4 : 4 * (Real.pi / q) ≤
              2 * Real.pi - 2 * Real.pi * j / q := by
            simpa [mul_div_assoc] using hge
          have hsum : 3 * (Real.pi / q) <
              2 * Real.pi - 2 * Real.pi * j / q + θ := by
            linarith [h4, hθ_lower]
          linarith
        have hle2 : 2 * Real.pi / q - |θ| ≤ 2 * Real.pi - (2 * Real.pi * j / q - θ) := by
          have hsub_q : 2 * Real.pi * (q - 2 : ℝ) / q = 2 * Real.pi - 4 * Real.pi / q := by
            field_simp [hq'.ne']; ring
          have hj_bound : 4 * Real.pi / q ≤ 2 * Real.pi - 2 * Real.pi * j / q := by
            linarith
          have hleft : 2 * Real.pi / q - |θ| ≤ 4 * Real.pi / q + θ := by
            have h1 : -|θ| ≤ θ := neg_abs_le θ
            have h2 : 2 * Real.pi / q ≤ 4 * Real.pi / q := by
              have hpiq_pos : 0 < Real.pi / q := div_pos Real.pi_pos hq'
              have : 2 * (Real.pi / q) ≤ 4 * (Real.pi / q) := by linarith
              simpa [mul_div_assoc] using this
            linarith
          have hright : 4 * Real.pi / q + θ ≤
              2 * Real.pi - (2 * Real.pi * j / q - θ) := by linarith
          exact le_trans hleft hright
        exact Real.strictAntiOn_cos.antitoneOn h1 hmem2 hle2
    have hnorm_adj :
        min ‖u - zetaQ q‖ ‖u - zetaQ q ^ (q - 1)‖ ≤ ‖u - zetaQ q ^ j‖ := by
      have hsq_j : ‖u - zetaQ q ^ j‖ ^ 2 = ‖u‖ ^ 2 + 1 - 2 * ‖u‖ * Real.cos (2 * Real.pi * j / q - θ) := by
        have hz : zetaQ q ^ j = Complex.exp ((2 * Real.pi * j / q : ℝ) * Complex.I) := by
          unfold zetaQ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hz]; exact hnorm_formula (2 * Real.pi * j / q)
      have hsq_1 : ‖u - zetaQ q‖ ^ 2 = ‖u‖ ^ 2 + 1 - 2 * ‖u‖ * Real.cos (2 * Real.pi / q - θ) := by
        simpa [zetaQ] using hnorm_formula (2 * Real.pi / q)
      have hsq_q : ‖u - zetaQ q ^ (q - 1)‖ ^ 2 =
          ‖u‖ ^ 2 + 1 - 2 * ‖u‖ * Real.cos (2 * Real.pi / q + θ) := by
        have hcos : Real.cos (-(2 * Real.pi / q) - θ) =
            Real.cos (2 * Real.pi / q + θ) := by
          rw [show -(2 * Real.pi / q) - θ = -(2 * Real.pi / q + θ) by ring,
            Real.cos_neg]
        rw [zetaQ_pow_sub_one hq]
        simpa only [Complex.ofReal_neg, neg_mul, hcos] using
          (hnorm_formula (-(2 * Real.pi / q)))
      have hsq_min : min (‖u - zetaQ q‖ ^ 2) (‖u - zetaQ q ^ (q - 1)‖ ^ 2) ≤ ‖u - zetaQ q ^ j‖ ^ 2 := by
        rw [hsq_1, hsq_q, hsq_j]
        rcases abs_cases θ with ⟨habs, _⟩ | ⟨habs, _⟩
        · refine min_le_of_left_le ?_
          rw [habs] at hcos_le; nlinarith [norm_nonneg u]
        · refine min_le_of_right_le ?_
          rw [habs, sub_neg_eq_add] at hcos_le; nlinarith [norm_nonneg u]
      have hle_min : (min ‖u - zetaQ q‖ ‖u - zetaQ q ^ (q - 1)‖) ^ 2 ≤ ‖u - zetaQ q ^ j‖ ^ 2 := by
        rcases le_total ‖u - zetaQ q‖ ‖u - zetaQ q ^ (q - 1)‖ with h | h
        · rw [min_eq_left h, ← min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
          exact hsq_min
        · rw [min_eq_right h, ← min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
          exact hsq_min
      exact (sq_le_sq₀ (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).1 hle_min
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hw_j : ‖w - biteCenter q c j‖ ≤ Rout := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have huz : ∀ m, ‖w - biteCenter q c m‖ = ‖c‖ * ‖u - zetaQ q ^ m‖ := fun m ↦ by
      have heq : w - biteCenter q c m = (-c) * (u - zetaQ q ^ m) := by
        dsimp [u, biteCenter]; field_simp [hc]; ring
      rw [heq, norm_mul, norm_neg]
    have hnot1 : Rout < ‖w - biteCenter q c 1‖ := by
      by_contra hle
      exact hw.2 (Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm]
        using (le_of_not_gt hle)))
    have hnotq : Rout < ‖w - biteCenter q c (q - 1)‖ := by
      by_contra hle
      exact hw.2 (Or.inr (by simpa [Metric.mem_closedBall, dist_eq_norm]
        using (le_of_not_gt hle)))
    have hmin_ge : Rout / ‖c‖ < min ‖u - zetaQ q‖ ‖u - zetaQ q ^ (q - 1)‖ := by
      rw [huz 1, pow_one] at hnot1; rw [huz (q - 1)] at hnotq
      exact lt_min ((div_lt_iff₀' hc_pos).2 hnot1) ((div_lt_iff₀' hc_pos).2 hnotq)
    have hle_j : Rout < ‖c‖ * ‖u - zetaQ q ^ j‖ :=
      (div_lt_iff₀' hc_pos).1 (lt_of_lt_of_le hmin_ge hnorm_adj)
    rw [← huz j] at hle_j
    exact (not_lt_of_ge hw_j) hle_j

/-- Every forward sibling `c + ζ_q^j (w - c)` of a point in the full crescent lies
strictly outside the sibling disk of radius `Rout`. -/
theorem crescent_sibling_escape {_p q : ℕ} (hq3 : 3 ≤ q) {c w : ℂ} (_hc : c ≠ 0)
    {Rin Rout : ℝ} (_hRin0 : 0 ≤ Rin) (_hio : Rin < Rout)
    (hw : w ∈ crescentAll q c Rin Rout) :
    ∀ j, 1 ≤ j → j ≤ q - 1 →
      Rout < ‖c + zetaQ q ^ j * (w - c)‖ := by
  intro j hj1 hjq
  have hq : 0 < q := by omega
  have hqj_mem : q - j ∈ Finset.Icc 1 (q - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hnot : w ∉ Metric.closedBall (biteCenter q c (q - j)) Rout := by
    intro hmem
    exact hw.2 (Set.mem_iUnion₂.mpr ⟨q - j, hqj_mem, hmem⟩)
  have hfar : Rout < ‖w - biteCenter q c (q - j)‖ := by
    by_contra hle
    exact hnot (by simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_not_gt hle)
  have hζ : ‖zetaQ q‖ = 1 := by
    simpa [zetaQ] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi / q)
  have hζnorm : ‖zetaQ q ^ j‖ = 1 := by
    rw [Complex.norm_pow, hζ, one_pow]
  have hrot : c + zetaQ q ^ j * (w - c) =
      zetaQ q ^ j * (w - biteCenter q c (q - j)) := by
    have hpow : zetaQ q ^ j * zetaQ q ^ (q - j) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega), zetaQ_pow_eq_one hq]
    have hc' : zetaQ q ^ j * (c * (1 - zetaQ q ^ (q - j))) =
        zetaQ q ^ j * c - c := by
      have hc'' : zetaQ q ^ j * (c * zetaQ q ^ (q - j)) = c := by
        calc zetaQ q ^ j * (c * zetaQ q ^ (q - j))
            = c * (zetaQ q ^ j * zetaQ q ^ (q - j)) := by ring
          _ = c := by rw [hpow, mul_one]
      calc zetaQ q ^ j * (c * (1 - zetaQ q ^ (q - j)))
          = zetaQ q ^ j * c - zetaQ q ^ j * (c * zetaQ q ^ (q - j)) := by ring
        _ = zetaQ q ^ j * c - c := by rw [hc'']
    unfold biteCenter
    have hR : zetaQ q ^ j * (w - c * (1 - zetaQ q ^ (q - j))) =
        zetaQ q ^ j * w - (zetaQ q ^ j * c - c) := by
      rw [mul_sub, hc']
    rw [hR]
    ring
  rw [hrot, norm_mul, hζnorm, one_mul]
  exact hfar

/-- The `m`-th inverse branch is a genuine `p`-th root of `(w - c)^q`. -/
theorem psiBranch_spec {p q : ℕ} (hp : 0 < p) (_hq : 0 < q)
    {c γ0 w : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q) (m : ℕ) :
    (psiBranch p q c γ0 m w) ^ p = (w - c) ^ q := by
  let ω : ℂ := Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I)
  let u : ℂ := (w - c) / (-c)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hp)
  have hω : ω ^ p = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (p : ℂ) * (((2 * Real.pi * m / p : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hp0]
    rw [harg]
    have hm : ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hm, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hcpow : (u ^ ((q : ℂ) / (p : ℂ))) ^ p = u ^ q := by
    rw [← Complex.cpow_nat_mul]
    rw [mul_div_cancel₀ (q : ℂ) hp0, Complex.cpow_natCast]
  calc (psiBranch p q c γ0 m w) ^ p
      = ω ^ p * γ0 ^ p * (u ^ ((q : ℂ) / (p : ℂ))) ^ p := by
        simp [psiBranch, ω, u, mul_pow, mul_assoc]
    _ = 1 * (-c) ^ q * u ^ q := by rw [hω, hγ0, hcpow]
    _ = ((-c) * u) ^ q := by rw [one_mul, ← mul_pow]
    _ = (w - c) ^ q := by
      congr 1
      dsimp [u]
      field_simp [hc]

set_option maxHeartbeats 1000000 in
/-- On the crescent, the `p` inverse branches are injective: equality of two
branch values forces the same branch index and the same base point.  The branch
index is taken in `[0, p)`, since `ψ_{m+p} = ψ_m`. -/
theorem psiBranch_inj {p q : ℕ} (hp : 0 < p) (hq3 : 3 ≤ q)
    {c γ0 : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ crescentAll q c Rin Rout)
    (hw₂ : w₂ ∈ crescentAll q c Rin Rout)
    {m n : ℕ} (hm : m < p) (hn : n < p)
    (h : psiBranch p q c γ0 m w₁ = psiBranch p q c γ0 n w₂) :
    m = n ∧ w₁ = w₂ := by
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let u₁ : ℂ := (w₁ - c) / (-c)
  let u₂ : ℂ := (w₂ - c) / (-c)
  let s : ℝ := (q : ℝ) / (p : ℝ)
  have hs : s ≠ 0 := by
    dsimp [s]
    positivity
  have hw₁' : w₁ ∈ crescentTwo q c Rin Rout := by
    rw [← crescentAll_eq_crescentTwo hq3 c hc hRin0 hio]
    exact hw₁
  have hw₂' : w₂ ∈ crescentTwo q c Rin Rout := by
    rw [← crescentAll_eq_crescentTwo hq3 c hc hRin0 hio]
    exact hw₂
  obtain ⟨hre₁, hwedge₁, _⟩ := crescent_wedge_ineq hq3 hc hRin0 hio hw₁'
  obtain ⟨hre₂, hwedge₂, _⟩ := crescent_wedge_ineq hq3 hc hRin0 hio hw₂'
  have hu₁ : u₁ ≠ 0 := by
    intro h0
    have hre' : 0 < u₁.re := hre₁
    rw [h0] at hre'
    simp at hre'
  have hu₂ : u₂ ≠ 0 := by
    intro h0
    have hre' : 0 < u₂.re := hre₂
    rw [h0] at hre'
    simp at hre'
  have harg₁ : |u₁.arg| < Real.pi / q := by
    dsimp [u₁]
    exact abs_arg_lt_of_wedge (div_pos Real.pi_pos hq')
      (lt_of_le_of_lt (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (show (3 : ℝ) ≤ q by exact_mod_cast hq3)) (by linarith [Real.pi_pos]))
      hre₁ hwedge₁
  have harg₂ : |u₂.arg| < Real.pi / q := by
    dsimp [u₂]
    exact abs_arg_lt_of_wedge (div_pos Real.pi_pos hq')
      (lt_of_le_of_lt (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (show (3 : ℝ) ≤ q by exact_mod_cast hq3)) (by linarith [Real.pi_pos]))
      hre₂ hwedge₂
  have hγ0_ne : γ0 ≠ 0 := by
    intro h0
    have hneg : (-c) ^ q ≠ 0 := pow_ne_zero q (neg_ne_zero.mpr hc)
    apply hneg
    rw [← hγ0, h0]
    exact zero_pow (Nat.pos_iff_ne_zero.mp hp)
  let ω₁ : ℂ := Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I)
  let ω₂ : ℂ := Complex.exp ((2 * Real.pi * n / p : ℝ) * Complex.I)
  have hψ : ω₁ * γ0 * (u₁ ^ (s : ℂ)) = ω₂ * γ0 * (u₂ ^ (s : ℂ)) := by
    simpa [psiBranch, ω₁, ω₂, u₁, u₂, s] using h
  have hcancel : ω₁ * (u₁ ^ (s : ℂ)) = ω₂ * (u₂ ^ (s : ℂ)) := by
    apply mul_right_cancel₀ hγ0_ne
    calc ω₁ * (u₁ ^ (s : ℂ)) * γ0 = ω₁ * γ0 * (u₁ ^ (s : ℂ)) := by ring
      _ = ω₂ * γ0 * (u₂ ^ (s : ℂ)) := hψ
      _ = ω₂ * (u₂ ^ (s : ℂ)) * γ0 := by ring
  have hcpow₁ : u₁ ^ (s : ℂ) = Complex.exp (Complex.log u₁ * (s : ℂ)) := by
    rw [Complex.cpow_def]
    simp [hu₁]
  have hcpow₂ : u₂ ^ (s : ℂ) = Complex.exp (Complex.log u₂ * (s : ℂ)) := by
    rw [Complex.cpow_def]
    simp [hu₂]
  have hexp : Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I + Complex.log u₁ * (s : ℂ)) =
      Complex.exp ((2 * Real.pi * n / p : ℝ) * Complex.I + Complex.log u₂ * (s : ℂ)) := by
    calc Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I + Complex.log u₁ * (s : ℂ))
        = Complex.exp ((2 * Real.pi * m / p : ℝ) * Complex.I) * u₁ ^ (s : ℂ) := by
          rw [Complex.exp_add, hcpow₁]
      _ = ω₁ * u₁ ^ (s : ℂ) := by rfl
      _ = ω₂ * u₂ ^ (s : ℂ) := hcancel
      _ = Complex.exp ((2 * Real.pi * n / p : ℝ) * Complex.I) * u₂ ^ (s : ℂ) := by rfl
      _ = Complex.exp ((2 * Real.pi * n / p : ℝ) * Complex.I + Complex.log u₂ * (s : ℂ)) := by
          rw [Complex.exp_add, hcpow₂]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have hre := congrArg Complex.re hk
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.log_re, Complex.log_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, mul_zero, add_zero, zero_add] at him hre
  norm_num at him hre
  have hlog : Real.log ‖u₁‖ = Real.log ‖u₂‖ := by
    rcases hre with h | h
    · exact h
    · exact absurd h hs
  have hnorm : ‖u₁‖ = ‖u₂‖ :=
    Real.log_injOn_pos (show ‖u₁‖ ∈ Set.Ioi 0 from norm_pos_iff.mpr hu₁)
      (show ‖u₂‖ ∈ Set.Ioi 0 from norm_pos_iff.mpr hu₂) hlog
  have him' : 2 * Real.pi * (m : ℝ) / p + u₁.arg * (q / p) =
      2 * Real.pi * (n : ℝ) / p + u₂.arg * (q / p) + (k : ℝ) * (2 * Real.pi) := by
    simpa [s] using him
  have hmain : q * (u₁.arg - u₂.arg) =
      2 * Real.pi * ((n : ℝ) - (m : ℝ) + (k : ℝ) * (p : ℝ)) := by
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp'
    field_simp [hpne] at him' ⊢
    linarith
  have hD : |u₁.arg - u₂.arg| < 2 * Real.pi / q := by
    have h1 := abs_lt.mp harg₁
    have h2 := abs_lt.mp harg₂
    have h2pi : 2 * Real.pi / q = Real.pi / q + Real.pi / q := by ring
    rw [abs_lt, h2pi]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  have hDq : |q * (u₁.arg - u₂.arg)| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos hq']
    have h := mul_lt_mul_of_pos_left hD hq'
    calc q * |u₁.arg - u₂.arg| < q * (2 * Real.pi / q) := h
      _ = 2 * Real.pi := by field_simp [hq'.ne']
  have hzreal : |(n : ℝ) - (m : ℝ) + (k : ℝ) * (p : ℝ)| < 1 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [hmain] at hDq
    rw [abs_mul, abs_of_pos h2pi] at hDq
    exact (mul_lt_mul_iff_of_pos_left h2pi).mp (by simpa using hDq)
  have hzint_abs : |((n : ℤ) - (m : ℤ) + k * (p : ℤ))| < 1 := by
    have hcast : |(((n : ℤ) - (m : ℤ) + k * (p : ℤ) : ℤ) : ℝ)| < 1 := by
      push_cast
      exact hzreal
    exact_mod_cast hcast
  have hzint : ((n : ℤ) - (m : ℤ) + k * (p : ℤ)) = 0 :=
    Int.abs_lt_one_iff.mp hzint_abs
  have hnm_abs : |((n : ℤ) - (m : ℤ))| < (p : ℤ) := by
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hnz : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
    have hmp : (m : ℤ) < (p : ℤ) := by exact_mod_cast hm
    have hnp : (n : ℤ) < (p : ℤ) := by exact_mod_cast hn
    rw [abs_lt]
    constructor <;> omega
  have hk_eq : k * (p : ℤ) = -((n : ℤ) - (m : ℤ)) := by linarith [hzint]
  have hk_abs_int : |k| * (p : ℤ) < (p : ℤ) := by
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hNM_eq : (n : ℤ) - (m : ℤ) = -(k * (p : ℤ)) := by linarith [hk_eq]
    rw [hNM_eq, abs_neg, abs_mul, abs_of_pos hpz] at hnm_abs
    exact hnm_abs
  have hk_absR : ((|k| : ℤ) : ℝ) < 1 := by
    have hR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have h1 : ((|k| : ℤ) : ℝ) * (p : ℝ) < (p : ℝ) := by exact_mod_cast hk_abs_int
    nlinarith
  have hk_abs : |k| < 1 := by exact_mod_cast hk_absR
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_abs
  have hNM : (n : ℤ) - (m : ℤ) = 0 := by
    rw [hk0] at hzint
    simpa using hzint
  have hmn : n = m := by
    have hcast : (n : ℤ) = (m : ℤ) := by omega
    exact_mod_cast hcast
  have hD0 : u₁.arg = u₂.arg := by
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq'
    have hqD : q * (u₁.arg - u₂.arg) = 0 := by
      rw [hmain, hmn]
      simp [hk0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hqD).resolve_left hqne)
  have hu_eq : u₁ = u₂ := by
    calc u₁ = (‖u₁‖ : ℂ) * Complex.exp ((u₁.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I u₁).symm
      _ = (‖u₂‖ : ℂ) * Complex.exp ((u₂.arg : ℂ) * Complex.I) := by rw [hnorm, hD0]
      _ = u₂ := Complex.norm_mul_exp_arg_mul_I u₂
  have hw_eq : w₁ = w₂ := by
    have hne : (-c) ≠ 0 := neg_ne_zero.mpr hc
    have h1 : w₁ - c = w₂ - c := by
      have hcalc : u₁ * (-c) = u₂ * (-c) := by rw [hu_eq]
      calc w₁ - c = (w₁ - c) / (-c) * (-c) := (div_mul_cancel₀ _ hne).symm
        _ = u₁ * (-c) := rfl
        _ = u₂ * (-c) := hcalc
        _ = (w₂ - c) / (-c) * (-c) := rfl
        _ = w₂ - c := div_mul_cancel₀ _ hne
    exact sub_left_injective h1
  exact ⟨hmn.symm, hw_eq⟩

set_option maxHeartbeats 4000000 in
/-- Distinct inverse branches have disjoint images on the crescent. -/
theorem psiBranch_disjoint {p q : ℕ} (hp : 0 < p) (hq3 : 3 ≤ q)
    {c γ0 : ℂ} (hc : c ≠ 0) (hγ0 : γ0 ^ p = (-c) ^ q)
    {Rin Rout : ℝ} (hRin0 : 0 ≤ Rin) (hio : Rin < Rout)
    {m n : ℕ} (hm : m < p) (hn : n < p) (hmn : m ≠ n) :
    Disjoint (psiBranch p q c γ0 m '' crescentAll q c Rin Rout)
      (psiBranch p q c γ0 n '' crescentAll q c Rin Rout) := by
  rw [Set.disjoint_left]
  rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
  exact hmn (psiBranch_inj hp hq3 hc hγ0 hRin0 hio hw₁ hw₂ hm hn hEq.symm).1

#print axioms VoronoiCrescentPQ.zetaQ_pow_eq_one
#print axioms VoronoiCrescentPQ.crescent_wedge_ineq
#print axioms VoronoiCrescentPQ.abs_arg_lt_of_wedge
#print axioms VoronoiCrescentPQ.crescentAll_eq_crescentTwo
#print axioms VoronoiCrescentPQ.crescent_sibling_escape
#print axioms VoronoiCrescentPQ.psiBranch_spec
#print axioms VoronoiCrescentPQ.psiBranch_inj
#print axioms VoronoiCrescentPQ.psiBranch_disjoint

end VoronoiCrescentPQ
