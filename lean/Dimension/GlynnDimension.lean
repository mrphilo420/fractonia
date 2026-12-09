/-
Scratch formalization for the two passing hypotheses after EGM round 3.

EVO-101: the minus branch is a branch of the (3,2) correspondence; the
         numerical saddle-node c* ~ -0.1852 is NOT formalized here.
EVO-103: the (3,2) correspondence is contained in the (6,4) correspondence;
         the four 6/4 branches carry the even/odd copy labels; the numerical
         7.69% switching gap is NOT formalized here.

Everything below is proved; no `sorry`.
-/
import Mathlib

noncomputable section
open Complex Filter Topology
open MeasureTheory

namespace GlynnDimension

/-- The (3,2) correspondence: one step is a branch of `(w-c)^2 = z^3`. -/
def Branch32 (c z w : ℂ) : Prop := (w - c) ^ 2 = z ^ 3

/-- The (6,4) correspondence: one step is a branch of `(w-c)^4 = z^6`. -/
def Branch64 (c z w : ℂ) : Prop := (w - c) ^ 4 = z ^ 6

/-- Every (3,2) branch is a (6,4) branch. This is the orbit-level inclusion
behind `K_{3,2} ⊆ K_{6,4}`. -/
theorem branch32_to_branch64 {c z w : ℂ} (h : Branch32 c z w) :
    Branch64 c z w := by
  unfold Branch32 at h
  unfold Branch64
  rw [show (w - c) ^ 4 = ((w - c) ^ 2) ^ 2 by ring, h]
  ring

/-- The (6,4) relation factors into the two (3,2) copies. -/
theorem factor_four_six (c z w : ℂ) :
    (w - c) ^ 4 = z ^ 6 ↔
      ((w - c) ^ 2 - z ^ 3) * ((w - c) ^ 2 + z ^ 3) = 0 := by
  rw [show ((w - c) ^ 2 - z ^ 3) * ((w - c) ^ 2 + z ^ 3) = (w - c) ^ 4 - z ^ 6 by ring]
  exact sub_eq_zero.symm

/-- `(sqrt x)^2 = x` for every complex `x`, including `0`. -/
theorem sqrt_sq (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  simp [Complex.sqrt]

/-- EVO-101, algebraic core: the minus map `z ↦ c - sqrt(z^3)` is a branch of
the (3,2) correspondence. The numerical onset `c* ~ -0.1852` is not part of
this statement. -/
theorem minus_branch (c z : ℂ) :
    Branch32 c z (c - Complex.sqrt (z ^ 3)) := by
  unfold Branch32
  have h : c - Complex.sqrt (z ^ 3) - c = -Complex.sqrt (z ^ 3) := by ring
  rw [h]
  simpa using sqrt_sq (z ^ 3)

/-- The `k = 0` 6/4 branch is the even copy: `(w-c)^2 = z^3`. -/
theorem branch_label_zero (c z : ℂ) :
    ((c + Complex.I ^ 0 * Complex.sqrt (z ^ 3)) - c) ^ 2 = z ^ 3 := by
  simp [sqrt_sq]

/-- The `k = 1` 6/4 branch is the odd copy: `(w-c)^2 = -z^3`. -/
theorem branch_label_one (c z : ℂ) :
    ((c + Complex.I ^ 1 * Complex.sqrt (z ^ 3)) - c) ^ 2 = -z ^ 3 := by
  rw [show c + Complex.I ^ 1 * Complex.sqrt (z ^ 3) - c
      = Complex.I * Complex.sqrt (z ^ 3) by ring]
  rw [mul_pow, show Complex.I ^ 2 = -1 by norm_num [Complex.I_mul_I], sqrt_sq]
  ring

/-- The `k = 2` 6/4 branch is even again. -/
theorem branch_label_two (c z : ℂ) :
    ((c + Complex.I ^ 2 * Complex.sqrt (z ^ 3)) - c) ^ 2 = z ^ 3 := by
  rw [show c + Complex.I ^ 2 * Complex.sqrt (z ^ 3) - c
      = -(Complex.sqrt (z ^ 3)) by norm_num [Complex.I_mul_I]]
  rw [neg_sq, sqrt_sq]

/-- The `k = 3` 6/4 branch is odd again. -/
theorem branch_label_three (c z : ℂ) :
    ((c + Complex.I ^ 3 * Complex.sqrt (z ^ 3)) - c) ^ 2 = -z ^ 3 := by
  rw [show c + Complex.I ^ 3 * Complex.sqrt (z ^ 3) - c
      = -(Complex.I * Complex.sqrt (z ^ 3)) by norm_num [Complex.I_mul_I]]
  rw [neg_sq, mul_pow, show Complex.I ^ 2 = -1 by norm_num [Complex.I_mul_I], sqrt_sq]
  ring

/-- The even copy of the (6,4) relation: `(w-c)^2 = z^3`. -/
def CopyEven (c z w : ℂ) : Prop := (w - c) ^ 2 = z ^ 3

/-- The odd copy of the (6,4) relation: `(w-c)^2 = -z^3`. -/
def CopyOdd (c z w : ℂ) : Prop := (w - c) ^ 2 = -z ^ 3

/-- Every (6,4) branch belongs to exactly one of the two copies. -/
theorem branch64_even_or_odd {c z w : ℂ} (h : Branch64 c z w) :
    CopyEven c z w ∨ CopyOdd c z w := by
  have hfac : ((w - c) ^ 2 - z ^ 3) * ((w - c) ^ 2 + z ^ 3) = 0 :=
    (factor_four_six c z w).mp h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact eq_neg_of_add_eq_zero_left h2

/-- The filled set of the (3,2) correspondence at parameter `c`. -/
def Filled32 (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = z ∧
      (∀ n, Branch32 c (u n) (u (n + 1))) ∧
      ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M}

/-- The filled set of the (6,4) correspondence at parameter `c`. -/
def Filled64 (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = z ∧
      (∀ n, Branch64 c (u n) (u (n + 1))) ∧
      ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M}

/-- EVO-103, inclusion: the (3,2) filled set is contained in the (6,4) filled
set. The strictness and the 7.69% switching gap are numerical and are not
formalized here. -/
theorem Filled32_subset_Filled64 (c : ℂ) : Filled32 c ⊆ Filled64 c := by
  rintro z ⟨u, h0, horb, hbdd⟩
  exact ⟨u, h0, fun n => branch32_to_branch64 (horb n), hbdd⟩

/-! ## Statements of the remaining pieces (not proved) -/

/-- The period-3 system `u_{i+1}^2 = c + u_i^3` (cyclic). Statement only; the
numerical period-3 certificate at `c = -0.2` is a Krawczyk computation in
Python, not a Lean proof. -/
def Period3System (c u0 u1 u2 : ℂ) : Prop :=
  u1 ^ 2 = c + u0 ^ 3 ∧ u2 ^ 2 = c + u1 ^ 3 ∧ u0 ^ 2 = c + u2 ^ 3

/-- The straight-line geometric hypothesis of the tangent obstruction: `J`
lies on the real line through `p` in direction `v`, and `f` maps `J` into that
line. The sequence form is proved below (`tangent_cone_im_eq_zero`); the
bundled hypothesis is kept as a statement for the global form. -/
def TangentLineHypothesis (f : ℂ → ℂ) (p v : ℂ) (J : Set ℂ) : Prop :=
  v ≠ 0 ∧ p ∈ J ∧ f p = p ∧
  (∀ z ∈ J, ∃ r : ℝ, z = p + (r : ℂ) * v) ∧
  (∀ z ∈ J, ∃ r : ℝ, f z = p + (r : ℂ) * v)

/-- The specific L2 condition at a parameter `c`: if the limit set has
Hausdorff dimension 1, it is contained in a real-analytic curve. This is the
condition needed at `cM`, where `J = K` (Siqueira 2025b, Theorem 7.3), so
`Filled32 cM` is the Julia set; the IFS/repeller hypothesis is carried by the
cited Siqueira theorems (subhyperbolicity and `J=K`), not by this statement.
`ContDiff ℝ ⊤` is a smooth placeholder for real-analytic. -/
def L2At (c : ℂ) : Prop :=
  dimH (Filled32 c) = 1 →
    ∃ γ : ℝ → ℂ, ContDiff ℝ ⊤ γ ∧ Filled32 c ⊆ Set.range γ

/-- The conditional DIM-000 conclusion at a parameter. Connectedness is a
theorem at `cM` (Siqueira 2022, Theorem 2.1; Siqueira 2025b, Theorem 7.3);
`L2At c` is the one open condition. -/
def DIM000Conditional (c : ℂ) : Prop :=
  IsConnected (Filled32 c) → L2At c →
    (1 : ENNReal) < dimH (Filled32 c)

/-! ## Tangent obstruction (linear core) -/

/-- If `lam * z` lies on the real line spanned by a nonzero `z`, then `lam` is
real. This is the linear core of the tangent obstruction: a real tangent line
cannot be invariant under multiplication by a non-real multiplier. -/
lemma im_eq_zero_of_mul_mem_real_span {lam z : ℂ} (hz : z ≠ 0)
    (h : lam * z ∈ Submodule.span ℝ ({z} : Set ℂ)) : lam.im = 0 := by
  rcases Submodule.mem_span_singleton.mp h with ⟨r, hr⟩
  have hlam : lam = (r : ℂ) := mul_right_cancel₀ hz (by simpa [smul_eq_mul] using hr.symm)
  rw [hlam, Complex.ofReal_im]

/-- Contrapositive: a non-real multiplier has no nonzero real invariant line. -/
lemma no_real_tangent_of_im_ne_zero {lam z : ℂ} (hz : z ≠ 0) (hlam : lam.im ≠ 0) :
    lam * z ∉ Submodule.span ℝ ({z} : Set ℂ) := by
  intro h
  exact hlam (im_eq_zero_of_mul_mem_real_span hz h)

/-- Sequence form of the geometric tangent-cone lemma. Suppose `f` fixes `p`,
is differentiable at `p` with derivative `lam`, and maps the real line
`p + R v` into itself along a sequence `p + t_n v` with `t_n -> 0`, `t_n ≠ 0`:
`f (p + t_n v) = p + s_n v`. Then `lam` is real, i.e. it preserves the tangent
line. This is the straight-line local model of Lemma G of the dimension note;
the general real-analytic-curve case (where the images have the form
`p + s_n v + o(s_n)`) is not formalized here. -/
lemma tangent_cone_im_eq_zero
    {f : ℂ → ℂ} {p v lam : ℂ} (hv : v ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {t : ℕ → ℝ} (ht0 : ∀ n, t n ≠ 0) (ht : Tendsto t atTop (𝓝 0))
    {s : ℕ → ℝ}
    (hmap : ∀ n, f (p + (t n : ℂ) * v) = p + (s n : ℂ) * v) :
    lam.im = 0 := by
  have hz_tend : Tendsto (fun n => p + (t n : ℂ) * v) atTop (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.tendsto 0 |>.comp ht
      have htv : Tendsto (fun n => (t n : ℂ) * v) atTop (𝓝 0) := by
        simpa using h1.mul_const v
      simpa using tendsto_const_nhds.add htv
    · filter_upwards with n
      intro h
      apply ht0 n
      have h' : (t n : ℂ) * v = 0 := by
        have := congrArg (fun w : ℂ => w - p) h
        simpa using this
      exact_mod_cast (mul_eq_zero.mp h').resolve_right hv
  have hslope : Tendsto (fun n => slope f p (p + (t n : ℂ) * v)) atTop (𝓝 lam) :=
    hder.tendsto_slope.comp hz_tend
  have hq : ∀ n, slope f p (p + (t n : ℂ) * v) = ((s n / t n : ℝ) : ℂ) := by
    intro n
    have hz : p + (t n : ℂ) * v - p = (t n : ℂ) * v := by ring
    have hf : f (p + (t n : ℂ) * v) - f p = (s n : ℂ) * v := by
      rw [hmap n, hp]; ring
    rw [slope, vsub_eq_sub, hz, hf, smul_eq_mul, Complex.ofReal_div]
    have ht0c : (t n : ℂ) ≠ 0 := by exact_mod_cast ht0 n
    field_simp
  have hreal : Tendsto (fun n => ((s n / t n : ℝ) : ℂ)) atTop (𝓝 lam) := by
    simpa [hq] using hslope
  have him : Tendsto (fun n => (((s n / t n : ℝ) : ℂ).im)) atTop (𝓝 lam.im) :=
    (Complex.continuous_im.tendsto lam).comp hreal
  simpa [eq_comm] using him

/-- A limit of normalized vectors has norm one. -/
lemma norm_eq_one_of_tendsto_unit {x : ℕ → ℂ} {u : ℂ} (hx : ∀ n, x n ≠ 0)
    (hu : Tendsto (fun n => x n / ‖x n‖) atTop (𝓝 u)) : ‖u‖ = 1 := by
  have hunit : Tendsto (fun n => ‖x n / ‖x n‖‖) atTop (𝓝 ‖u‖) := hu.norm
  have hone : (fun n => ‖x n / ‖x n‖‖) = fun _ => (1 : ℝ) := by
    funext n
    simp [hx n]
  rw [hone] at hunit
  exact (tendsto_nhds_unique tendsto_const_nhds hunit).symm

/-- Two unit vectors on the same real line differ by a sign. -/
lemma eq_or_eq_neg_of_smul_of_norm_eq_one {u w v : ℂ} {ru rw : ℝ}
    (hu : u = (ru : ℂ) * v) (hw : w = (rw : ℂ) * v) (hv : v ≠ 0)
    (hun : ‖u‖ = 1) (hwn : ‖w‖ = 1) : w = u ∨ w = -u := by
  rw [hu] at hun ⊢
  rw [hw] at hwn ⊢
  have hvpos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : |ru| * ‖v‖ = 1 := by simpa [norm_mul] using hun
  have h2 : |rw| * ‖v‖ = 1 := by simpa [norm_mul] using hwn
  have h3 : |ru| = |rw| := mul_right_cancel₀ (ne_of_gt hvpos) (h1.trans h2.symm)
  rcases abs_eq_abs.mp h3 with h | h
  · left; rw [h]
  · right; rw [h]; push_cast; ring

/-- Secant-direction limit for a differentiable curve, with either orientation.
If `γ` is differentiable at `0` with nonzero derivative `v`, `t n → 0`, and
`σ t n > 0` for a sign `σ = ±1`, then the normalized secant directions converge
to `σ v / ‖v‖`. This is the analytic input for the finite-union tangent-cone
lemma: a smooth arc has a well-defined secant direction at a smooth point. -/
lemma secant_direction_tendsto_signed
    {γ : ℝ → ℂ} {v : ℂ} (hγ : HasDerivAt γ v 0) (hv : v ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < σ * t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => (γ (t n) - γ 0) / ‖γ (t n) - γ 0‖) atTop
      (𝓝 ((σ : ℂ) * v / ‖v‖)) := by
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have ht_ne : ∀ n, t n ≠ 0 := by
    intro n h
    have := ht0 n
    rw [h, mul_zero] at this
    exact lt_irrefl 0 this
  have ht_tend : Tendsto t atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht, Eventually.of_forall ht_ne⟩
  have hslope : Tendsto (fun n => slope γ 0 (t n)) atTop (𝓝 v) :=
    hγ.tendsto_slope.comp ht_tend
  have hv_norm : (‖v‖ : ℂ) ≠ 0 := by
    simpa using (norm_ne_zero_iff.mpr hv : (‖v‖ : ℝ) ≠ 0)
  have hnormC : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) v :=
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
  have hcont : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) v :=
    continuousAt_id.div hnormC hv_norm
  have hcomp : Tendsto (fun n => slope γ 0 (t n) / ‖slope γ 0 (t n)‖) atTop
      (𝓝 (v / ‖v‖)) := hcont.tendsto.comp hslope
  -- the two normalized quantities differ by the sign `σ`
  have heq : ∀ n, (γ (t n) - γ 0) / ‖γ (t n) - γ 0‖
      = (σ : ℂ) * (slope γ 0 (t n) / ‖slope γ 0 (t n)‖) := by
    intro n
    have htpos : 0 < σ * t n := ht0 n
    have htn : (t n : ℂ) ≠ 0 := by exact_mod_cast ht_ne n
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσne
    have hσt : (σ * t n : ℝ) = |t n| := by
      rcases hσ with rfl | rfl
      · simp [abs_of_pos (by linarith [htpos] : (0 : ℝ) < t n)]
      · simp [abs_of_neg (by linarith [htpos] : t n < 0)]
    have hsl : slope γ 0 (t n) = (γ (t n) - γ 0) / (t n : ℂ) := by
      rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    have hnorm : ‖slope γ 0 (t n)‖ = ‖γ (t n) - γ 0‖ / (σ * t n) := by
      rw [hsl, norm_div, hσt, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : γ (t n) - γ 0 = 0
    · simp [hsl, hx]
    · have hσsq : (σ : ℂ) ^ 2 = 1 := by
        rcases hσ with rfl | rfl <;> norm_num
      rw [hnorm, hsl, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp
      rw [hσsq]
  have hmul : Tendsto (fun n => (σ : ℂ) * (slope γ 0 (t n) / ‖slope γ 0 (t n)‖)) atTop
      (𝓝 ((σ : ℂ) * (v / ‖v‖))) := tendsto_const_nhds.mul hcomp
  have htarget : (σ : ℂ) * (v / ‖v‖) = (σ : ℂ) * v / ‖v‖ := by ring
  simpa [heq, htarget] using hmul

/-- Positive-parameter secant-direction limit: the `σ = 1` case. -/
lemma secant_direction_tendsto
    {γ : ℝ → ℂ} {v : ℂ} (hγ : HasDerivAt γ v 0) (hv : v ≠ 0)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => (γ (t n) - γ 0) / ‖γ (t n) - γ 0‖) atTop
      (𝓝 (v / ‖v‖)) := by
  simpa using secant_direction_tendsto_signed (σ := 1) hγ hv (Or.inl rfl)
    (by simpa using ht0) ht

/-- Conditional secant-cone lemma. If `f` fixes `p`, is differentiable at `p`
with derivative `lam`, maps a sequence `z n ∈ J` to points whose secant
directions stay in a real line `L = R v`, and both the secant directions of
`z n` and of `f (z n)` converge, then `lam` preserves `L` and is real.

The two limit hypotheses `hu` and `hw` are the analytic content of the
tangent-cone step; the conclusion is the algebra. -/
lemma tangent_cone_im_eq_zero_of_secant
    {f : ℂ → ℂ} {p v lam u w : ℂ}
    (hv : v ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p)) (hz0 : ∀ n, z n ≠ p)
    (hu : Tendsto (fun n => (z n - p) / ‖z n - p‖) atTop (𝓝 u))
    (hw0 : ∀ n, f (z n) ≠ p)
    (hw : Tendsto (fun n => (f (z n) - p) / ‖f (z n) - p‖) atTop (𝓝 w))
    (hu_line : ∃ r : ℝ, u = (r : ℂ) * v)
    (hw_line : ∃ r : ℝ, w = (r : ℂ) * v) :
    lam.im = 0 := by
  have hz_tend : Tendsto z atTop (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hz, by filter_upwards with n; exact hz0 n⟩
  have hslope : Tendsto (fun n => slope f p (z n)) atTop (𝓝 lam) :=
    hder.tendsto_slope.comp hz_tend
  -- the normalized difference quotient `(f z - p) / ‖z - p‖`
  have hleft : ∀ n, slope f p (z n) * ((z n - p) / ‖z n - p‖)
      = (f (z n) - p) / ‖z n - p‖ := by
    intro n
    have hzn : z n - p ≠ 0 := sub_ne_zero.mpr (hz0 n)
    rw [slope, vsub_eq_sub, smul_eq_mul, hp]
    field_simp
  have hleft_tend : Tendsto (fun n => (f (z n) - p) / ‖z n - p‖) atTop (𝓝 (lam * u)) := by
    simpa [hleft] using hslope.mul hu
  -- the scalar ratio `r n = ‖f z - p‖ / ‖z - p‖`, and the same quotient
  let r : ℕ → ℝ := fun n => ‖f (z n) - p‖ / ‖z n - p‖
  have hr_tend : Tendsto r atTop (𝓝 ‖lam * u‖) := by
    simpa [r] using hleft_tend.norm
  have hrw : ∀ n, ((r n : ℝ) : ℂ) * ((f (z n) - p) / ‖f (z n) - p‖)
      = (f (z n) - p) / ‖z n - p‖ := by
    intro n
    have hzn : ‖z n - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz0 n))
    have hfn : ‖f (z n) - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hw0 n))
    have hr : ((r n : ℝ) : ℂ) = (‖f (z n) - p‖ : ℂ) / ‖z n - p‖ := by
      simp [r, Complex.ofReal_div]
    have hfnC : (↑‖f (z n) - p‖ : ℂ) ≠ 0 := by exact_mod_cast hfn
    rw [hr]
    field_simp
  have hlim : lam * u = ((‖lam * u‖ : ℝ) : ℂ) * w := by
    have hrC : Tendsto (fun n => ((r n : ℝ) : ℂ)) atTop
        (𝓝 ((‖lam * u‖ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (‖lam * u‖)).comp hr_tend
    have hsame : Tendsto (fun n => ((r n : ℝ) : ℂ) *
        ((f (z n) - p) / ‖f (z n) - p‖)) atTop (𝓝 (lam * u)) := by
      simpa [hrw] using hleft_tend
    exact tendsto_nhds_unique hsame (hrC.mul hw)
  -- `u` and `w` are unit vectors on one line, hence `w = ± u`
  have hun : ‖u‖ = 1 :=
    norm_eq_one_of_tendsto_unit (fun n => sub_ne_zero.mpr (hz0 n)) hu
  have hwn : ‖w‖ = 1 :=
    norm_eq_one_of_tendsto_unit (fun n => sub_ne_zero.mpr (hw0 n)) hw
  rcases hu_line with ⟨ru, rfl⟩
  rcases hw_line with ⟨rw, rfl⟩
  have hne : (ru : ℂ) * v ≠ 0 := by
    refine mul_ne_zero ?_ hv
    intro h0
    rw [h0] at hun
    simp at hun
  rcases eq_or_eq_neg_of_smul_of_norm_eq_one rfl rfl hv hun hwn with h | h
  · rw [h] at hlim
    have hlam : lam = ((‖lam * ((ru : ℂ) * v)‖ : ℝ) : ℂ) := mul_right_cancel₀ hne hlim
    rw [hlam]; simp
  · rw [h] at hlim
    have h' : lam * ((ru : ℂ) * v)
        = (-((‖lam * ((ru : ℂ) * v)‖ : ℝ) : ℂ)) * ((ru : ℂ) * v) := by
      nth_rewrite 1 [hlim]; ring
    have hlam : lam = -((‖lam * ((ru : ℂ) * v)‖ : ℝ) : ℂ) := mul_right_cancel₀ hne h'
    rw [hlam]; simp

/-! ## Finite-union tangent-cone lemma (Lemma `lem:tangent` of the note) -/

/-- **Pigeonhole**: a sequence `z n` lying in a finite union `⋃ i, A i` has a
subsequence lying in a single `A i`.  This is the combinatorial input of the
finite-union tangent-cone lemma. -/
lemma exists_subseq_mem_of_mem_finite_union
    {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : ι → Set X) (z : ℕ → X)
    (h : ∀ n, z n ∈ ⋃ i, A i) :
    ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, z (φ n) ∈ A i := by
  classical
  -- Color each index `n` by some `i` with `z n ∈ A i`.
  let g : ℕ → ι := fun n => Classical.choose (Set.mem_iUnion.mp (h n))
  have hg : ∀ n, z n ∈ A (g n) := fun n => Classical.choose_spec (Set.mem_iUnion.mp (h n))
  -- Infinite pigeons, finite holes: some fiber is infinite.
  have hfiber : ∃ i, (g ⁻¹' {i}).Infinite := by
    rcases Finite.exists_infinite_fiber g with ⟨i, hi⟩
    exact ⟨i, Set.infinite_coe_iff.mp hi⟩
  rcases hfiber with ⟨i, hi⟩
  -- An infinite fiber is unbounded, so it contains a strictly monotone subsequence.
  have hgt : ∀ N : ℕ, ∃ n > N, n ∈ g ⁻¹' {i} := by
    intro N
    rcases Set.Infinite.exists_gt hi N with ⟨n, hn, hgt⟩
    exact ⟨n, hgt, hn⟩
  rcases Nat.exists_strictMono_subsequence (P := fun n => n ∈ g ⁻¹' {i}) hgt with
    ⟨φ, hφmono, hφ⟩
  refine ⟨i, φ, hφmono, ?_⟩
  intro n
  have hgi : g (φ n) = i := by simpa using hφ n
  simpa [hgi] using hg (φ n)

/-- If `f` is differentiable at `p`, fixes `p`, and `f (z n) = p` along a sequence
`z n → p` with `z n ≠ p`, then the derivative is zero.  This is the trivial
degenerate case of the finite-union tangent-cone lemma (`f (z n) = p` along a
subsequence forces `lam = 0`, hence `lam.im = 0`). -/
lemma deriv_eq_zero_of_seq_maps_to_fixed_point
    {f : ℂ → ℂ} {p lam : ℂ} (hder : HasDerivAt f lam p) (hp : f p = p)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p)) (hz0 : ∀ n, z n ≠ p)
    (hfix : ∀ n, f (z n) = p) :
    lam = 0 := by
  have hz_tend : Tendsto z atTop (𝓝[≠] p) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hz, by filter_upwards with n; exact hz0 n⟩
  have hslope : Tendsto (fun n => slope f p (z n)) atTop (𝓝 lam) :=
    hder.tendsto_slope.comp hz_tend
  have hzero : (fun n => slope f p (z n)) = fun _ => (0 : ℂ) := by
    funext n
    rw [slope, vsub_eq_sub, smul_eq_mul, hp, hfix n]
    simp
  rw [hzero] at hslope
  exact (tendsto_nhds_unique tendsto_const_nhds hslope).symm

/-- Either the derivative vanishes, or the images stay off the fixed point
eventually along a sequence through it. This is the dichotomy behind the
degenerate case of the finite-union tangent-cone lemma. -/
lemma deriv_eq_zero_or_eventually_ne
    {f : ℂ → ℂ} {p lam : ℂ} (hder : HasDerivAt f lam p) (hp : f p = p)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p)) (hz0 : ∀ n, z n ≠ p) :
    lam = 0 ∨ ∀ᶠ n in atTop, f (z n) ≠ p := by
  by_cases h : ∀ᶠ n in atTop, f (z n) ≠ p
  · exact Or.inr h
  · left
    have hfreq : ∃ᶠ n in atTop, f (z n) = p := by
      rw [Filter.not_eventually] at h
      simpa using h
    obtain ⟨φ, hφ, hφp⟩ :=
      Nat.exists_strictMono_subsequence (Filter.frequently_atTop'.mp hfreq)
    exact deriv_eq_zero_of_seq_maps_to_fixed_point hder hp (hz.comp hφ.tendsto_atTop)
      (fun n => hz0 (φ n)) hφp

/-- If `v' = r * v` with `r : ℝ` and `v' ≠ 0`, then the unit secant direction
`v' / ‖v'‖` is a real multiple of `v`.  This is the "unique tangent line" step:
two arcs with tangent vectors differing by a real scalar have the same unit
directions up to the same real line. -/
lemma unit_direction_of_smul {v v' : ℂ} {r : ℝ} (hr : v' = (r : ℂ) * v) (hv' : v' ≠ 0) :
    v' / ‖v'‖ = ((r / ‖v'‖ : ℝ) : ℂ) * v := by
  have hv'C : (‖v'‖ : ℂ) ≠ 0 := by
    simpa using (norm_ne_zero_iff.mpr hv' : (‖v'‖ : ℝ) ≠ 0)
  rw [hr, Complex.ofReal_div]
  have hd : (‖(r : ℂ) * v‖ : ℂ) ≠ 0 := by
    simpa [hr] using hv'C
  field_simp [hd]

/-- **Two-arc tangent-cone lemma.** Suppose `f` fixes `p`, is differentiable at
`p` with derivative `lam`, and there are two arcs `γ, γ'` both through
`p = γ 0 = γ' 0` with nonzero derivatives `v, v'` that span the same real line
(`v'` is a real multiple of `v`). If a sequence `z n = γ (t n)` converges to `p`
with `σ t n > 0` (one of the two orientations), its images `f (z n)` lie on `γ'`
with `σ' s n > 0`, and both parameter sequences tend to `0`, then `lam` is real.
The signs matter only through the secant directions `σ v / ‖v‖` and
`σ' v' / ‖v'‖`, both of which still lie on the real line spanned by `v`. -/
lemma tangent_cone_im_eq_zero_of_two_arcs
    {f : ℂ → ℂ} {γ γ' : ℝ → ℂ} {p v v' lam : ℂ}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hv : v ≠ 0)
    (hγ'0 : γ' 0 = p) (hγ' : HasDerivAt γ' v' 0) (hv' : v' ≠ 0)
    (hsame : ∃ r : ℝ, v' = (r : ℂ) * v)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < σ * t n) (ht : Tendsto t atTop (𝓝 0))
    (hγtn : ∀ n, γ (t n) ≠ p)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < σ' * s n) (hst : Tendsto s atTop (𝓝 0))
    (hγ'sn : ∀ n, γ' (s n) ≠ p)
    (himg : ∀ n, f (γ (t n)) = γ' (s n)) :
    lam.im = 0 := by
  let z : ℕ → ℂ := fun n => γ (t n)
  have hz : Tendsto z atTop (𝓝 p) := by
    have hc : ContinuousAt γ 0 := hγ.continuousAt
    have := hc.tendsto.comp ht
    simpa [Function.comp_def, z, hγ0] using this
  have hz0 : ∀ n, z n ≠ p := by
    intro n
    simpa [z] using hγtn n
  have hu : Tendsto (fun n => (z n - p) / ‖z n - p‖) atTop
      (𝓝 ((σ : ℂ) * v / ‖v‖)) := by
    simpa [z, hγ0] using secant_direction_tendsto_signed hγ hv hσ ht0 ht
  have hw : Tendsto (fun n => (f (z n) - p) / ‖f (z n) - p‖) atTop
      (𝓝 ((σ' : ℂ) * v' / ‖v'‖)) := by
    simpa [z, himg, hγ'0] using secant_direction_tendsto_signed hγ' hv' hσ' hs0 hst
  have hw0 : ∀ n, f (z n) ≠ p := by
    intro n
    simpa [z, himg n] using hγ'sn n
  have hu_line : ∃ r : ℝ, (σ : ℂ) * v / ‖v‖ = (r : ℂ) * v := by
    refine ⟨σ / ‖v‖, ?_⟩
    rw [Complex.ofReal_div]
    ring
  have hw_line : ∃ r : ℝ, (σ' : ℂ) * v' / ‖v'‖ = (r : ℂ) * v := by
    rcases hsame with ⟨r0, hr0⟩
    refine ⟨σ' * r0 / ‖v'‖, ?_⟩
    rw [hr0, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  exact tangent_cone_im_eq_zero_of_secant
    (z := z) hv hder hp hz hz0 hu hw0 hw hu_line hw_line

/-- Single-arc tangent-cone lemma, the special case `γ' = γ` of the two-arc
lemma. If `J` lies on a differentiable arc `γ` through `p = γ 0`, `f` fixes `p`
and maps `J` into itself, and the image points `f (γ (t n))` are again on the arc
as `γ (s n)` with `s n > 0`, `s n → 0`, then the derivative is real. -/
lemma tangent_cone_im_eq_zero_of_arc
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {p v lam : ℂ}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hv : v ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {t : ℕ → ℝ} (ht0 : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (hγtn : ∀ n, γ (t n) ≠ p)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hst : Tendsto s atTop (𝓝 0))
    (hγsn : ∀ n, γ (s n) ≠ p)
    (himg : ∀ n, f (γ (t n)) = γ (s n)) :
    lam.im = 0 :=
  tangent_cone_im_eq_zero_of_two_arcs hγ0 hγ hv hγ0 hγ hv ⟨1, by simp⟩ hder hp
    (σ := 1) (σ' := 1) (Or.inl rfl) (Or.inl rfl)
    (by simpa using ht0) ht hγtn (by simpa using hs0) hst hγsn himg

/-- **A simple parametrized arc.** The arc is the image of the compact interval
`[-1, 1]` under a continuous injective map with `γ 0 = p`. This is the geometric
hypothesis; the reparametrization property used by the finite-union lemma is
proved from it in `IsParametrizedArc.exists_reparam`. -/
def IsParametrizedArc (γ : ℝ → ℂ) (p : ℂ) : Prop :=
  γ 0 = p ∧ ContinuousOn γ (Set.Icc (-1) 1) ∧ Set.InjOn γ (Set.Icc (-1) 1)

/-- **Reparametrization theorem.** Points of a simple compact arc that converge
to the base point have parameters that converge to `0`, after choosing a
subsequence and one of the two orientations. The sign is necessary: a sequence
can approach `p` through either side of the arc. -/
theorem IsParametrizedArc.exists_reparam {γ : ℝ → ℂ} {p : ℂ}
    (h : IsParametrizedArc γ p) :
    ∀ {z : ℕ → ℂ}, (∀ n, z n ∈ γ '' Set.Icc (-1 : ℝ) 1) →
      Tendsto z atTop (𝓝 p) → (∀ n, z n ≠ p) →
      ∃ (φ : ℕ → ℕ) (σ : ℝ) (t : ℕ → ℝ), StrictMono φ ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ n, γ (t n) = z (φ n)) ∧ (∀ n, 0 < σ * t n) ∧ Tendsto t atTop (𝓝 0) := by
  rintro z hz hzt hzne
  choose u hu_mem hu_eq using hz
  -- compactness: a subsequence of parameters converges
  obtain ⟨a, ha, φ, hφmono, hφtend⟩ := isCompact_Icc.tendsto_subseq hu_mem
  -- continuity: the images converge to `γ a`
  have hcomp : Tendsto (fun n => γ (u (φ n))) atTop (𝓝 (γ a)) :=
    (show Tendsto γ (𝓝[Set.Icc (-1) 1] a) (𝓝 (γ a)) from h.2.1 a ha).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hφtend, Eventually.of_forall fun n => hu_mem (φ n)⟩)
  -- the images also converge to `p`, hence `γ a = p`
  have hγa : γ a = p := by
    refine tendsto_nhds_unique hcomp ?_
    have hfun : (fun n => γ (u (φ n))) = fun n => z (φ n) := by
      funext n; exact hu_eq (φ n)
    rw [hfun]
    exact hzt.comp hφmono.tendsto_atTop
  -- injectivity on the arc forces `a = 0`
  have ha0 : a = 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
    have : γ a = γ 0 := by rw [hγa, h.1]
    exact (h.2.2.eq_iff ha h0mem).mp this
  have htend : Tendsto (fun n => u (φ n)) atTop (𝓝 0) := by
    have h : Tendsto (u ∘ φ) atTop (𝓝 0) := by simpa [ha0] using hφtend
    exact h
  -- parameters never vanish, because `z n ≠ p`
  have hne : ∀ n, u (φ n) ≠ 0 := by
    intro n h0
    exact hzne (φ n) (by rw [← hu_eq (φ n), h0, h.1])
  -- split into the two orientations
  have hsplit : (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, 0 < u (φ (ψ n))) ∨
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, u (φ (ψ n)) < 0) := by
    have key : ∀ a : ℕ → ℝ, (∀ n, a n ≠ 0) →
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, 0 < a (ψ n)) ∨
        (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, a (ψ n) < 0) := by
      intro a ha
      by_cases hpos : {n : ℕ | 0 < a n}.Infinite
      · left
        obtain ⟨ψ, hψ, hmem⟩ := Nat.exists_strictMono_subsequence
          (P := fun n => 0 < a n) (fun N => by
            obtain ⟨n, hn, hPn⟩ := Set.Infinite.exists_gt hpos N
            exact ⟨n, hPn, hn⟩)
        exact ⟨ψ, hψ, hmem⟩
      · right
        have hfin : {n : ℕ | 0 < a n}.Finite := Set.not_infinite.mp hpos
        have hneg : {n : ℕ | a n < 0}.Infinite :=
          hfin.infinite_compl.mono fun n hn =>
            lt_of_le_of_ne (le_of_not_gt hn) (ha n)
        obtain ⟨ψ, hψ, hmem⟩ := Nat.exists_strictMono_subsequence
          (P := fun n => a n < 0) (fun N => by
            obtain ⟨n, hn, hPn⟩ := Set.Infinite.exists_gt hneg N
            exact ⟨n, hPn, hn⟩)
        exact ⟨ψ, hψ, hmem⟩
    exact key (fun n => u (φ n)) (fun n => hne n)
  rcases hsplit with ⟨ψ, hψmono, hψpos⟩ | ⟨ψ, hψmono, hψneg⟩
  · refine ⟨φ ∘ ψ, 1, fun n => u (φ (ψ n)),
      hφmono.comp hψmono, Or.inl rfl, ?_, ?_, ?_⟩
    · intro n; exact hu_eq (φ (ψ n))
    · intro n; simpa using hψpos n
    · have h : Tendsto ((fun n => u (φ n)) ∘ ψ) atTop (𝓝 0) :=
        htend.comp hψmono.tendsto_atTop
      exact h
  · refine ⟨φ ∘ ψ, -1, fun n => u (φ (ψ n)),
      hφmono.comp hψmono, Or.inr rfl, ?_, ?_, ?_⟩
    · intro n; exact hu_eq (φ (ψ n))
    · intro n; simpa using hψneg n
    · have h : Tendsto ((fun n => u (φ n)) ∘ ψ) atTop (𝓝 0) :=
        htend.comp hψmono.tendsto_atTop
      exact h

/-- **Finite-union tangent-cone lemma, core.** Let `J` lie in a finite union of
simple arcs `γ i` through `p` (each `γ i 0 = p`, continuous and injective on
`[-1,1]`), let `f` fix `p`, be differentiable at `p` with derivative `lam`, and
map `J` into itself. If `p` is a non-isolated point of `J` (given by a sequence
`z n ∈ J` with `z n → p`, `z n ≠ p`), the arcs have a *unique* tangent line at
`p` (all `v i` are real multiples of a common direction), and the images stay
off `p`, then `lam.im = 0`.

The reparametrization of nearby points is *proved* from the simple-arc
hypothesis (`IsParametrizedArc.exists_reparam`); it is not an extra analytic
assumption. The sign `σ` there is needed because a sequence may approach `p`
through either side of an arc. -/
theorem tangent_cone_im_eq_zero_of_finite_union_core
    {f : ℂ → ℂ} {p lam : ℂ}
    {ι : Type} [Fintype ι] [Nonempty ι]
    {γ : ι → ℝ → ℂ} {v : ι → ℂ}
    (hparam : ∀ i, IsParametrizedArc (γ i) p)
    (hγ : ∀ i, HasDerivAt (γ i) (v i) 0)
    (hv : ∀ i, v i ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {J : Set ℂ} (hJ : J ⊆ ⋃ i, γ i '' Set.Icc (-1 : ℝ) 1)
    (hJf : Set.MapsTo f J J)
    {z : ℕ → ℂ} (hzJ : ∀ n, z n ∈ J) (hz : Tendsto z atTop (𝓝 p)) (hz0 : ∀ n, z n ≠ p)
    (hfz0 : ∀ n, f (z n) ≠ p)
    (hsame : ∀ i j, ∃ r : ℝ, v i = (r : ℂ) * v j) :
    lam.im = 0 := by
  -- Step 1: pigeonhole `z n` into a single arc `γ i`.
  have hz_union : ∀ n, z n ∈ ⋃ i, γ i '' Set.Icc (-1 : ℝ) 1 := fun n => hJ (hzJ n)
  rcases exists_subseq_mem_of_mem_finite_union
      (A := fun i => γ i '' Set.Icc (-1 : ℝ) 1) (z := z) hz_union with
    ⟨i, φ, hφmono, hφmem⟩
  -- Step 2: pigeonhole `f (z (φ n))` into a single arc `γ j`.
  let w : ℕ → ℂ := fun n => f (z (φ n))
  have hw_union : ∀ n, w n ∈ ⋃ i, γ i '' Set.Icc (-1 : ℝ) 1 :=
    fun n => hJ (hJf (hzJ (φ n)))
  rcases exists_subseq_mem_of_mem_finite_union
      (A := fun i => γ i '' Set.Icc (-1 : ℝ) 1) (z := w) hw_union with
    ⟨j, ψ, hψmono, hψmem⟩
  -- Combined strictly monotone subsequence.
  let φψ : ℕ → ℕ := fun n => φ (ψ n)
  have hφψmono : StrictMono φψ := hφmono.comp hψmono
  -- `z₁ n := z (φ (ψ n))` lies on arc `i`; its image lies on arc `j`.
  let z₁ : ℕ → ℂ := fun n => z (φψ n)
  have hz₁_mem : ∀ n, z₁ n ∈ γ i '' Set.Icc (-1 : ℝ) 1 := fun n => hφmem (ψ n)
  have hz₁_tend : Tendsto z₁ atTop (𝓝 p) := hz.comp hφψmono.tendsto_atTop
  have hz₁_ne : ∀ n, z₁ n ≠ p := fun n => hz0 (φψ n)
  -- Parametrize `z₁` on arc `i`: `γ i (t₁ n) = z₁ (φ₁ n)`, `σ₁ * t₁ n > 0`, `t₁ → 0`.
  rcases (hparam i).exists_reparam hz₁_mem hz₁_tend hz₁_ne with
    ⟨φ₁, σ₁, t₁, hφ₁mono, hσ₁, ht₁mem, ht₁pos, ht₁tend⟩
  -- `z₂ n := f (z₁ (φ₁ n))` lies on arc `j`.
  let z₂ : ℕ → ℂ := fun n => f (z₁ (φ₁ n))
  have hz₂_mem : ∀ n, z₂ n ∈ γ j '' Set.Icc (-1 : ℝ) 1 := fun n => hψmem (φ₁ n)
  have hz₂_tend : Tendsto z₂ atTop (𝓝 p) := by
    simpa [z₂, Function.comp_def, hp] using
      hder.continuousAt.tendsto.comp (hz₁_tend.comp hφ₁mono.tendsto_atTop)
  have hz₂_ne : ∀ n, z₂ n ≠ p := fun n => hfz0 (φ (ψ (φ₁ n)))
  -- Parametrize `z₂` on arc `j`: `γ j (s₁ n) = z₂ (φ₂ n)`, `σ₂ * s₁ n > 0`, `s₁ → 0`.
  rcases (hparam j).exists_reparam hz₂_mem hz₂_tend hz₂_ne with
    ⟨φ₂, σ₂, s₁, hφ₂mono, hσ₂, hs₁mem, hs₁pos, hs₁tend⟩
  -- Apply the two-arc lemma to `γ i` (carrying the `z`'s) and `γ j` (carrying the
  -- images), with parameters `t₁ (φ₂ n)` and `s₁ n`.
  exact tangent_cone_im_eq_zero_of_two_arcs
    (γ := γ i) (γ' := γ j) (p := p) (v := v i) (v' := v j) (lam := lam)
    ((hparam i).1) (hγ i) (hv i)
    ((hparam j).1) (hγ j) (hv j)
    (hsame j i)
    hder hp
    (σ := σ₁) (σ' := σ₂) hσ₁ hσ₂
    (t := fun n => t₁ (φ₂ n))
    (fun n => ht₁pos (φ₂ n))
    (ht₁tend.comp hφ₂mono.tendsto_atTop)
    (fun n => by simpa [ht₁mem] using hz₁_ne (φ₁ (φ₂ n)))
    (s := s₁)
    hs₁pos hs₁tend
    (fun n => by simpa [hs₁mem] using hz₂_ne (φ₂ n))
    (fun n => by rw [ht₁mem (φ₂ n)]; simpa [z₂] using (hs₁mem n).symm)

/-- **Finite-union tangent-cone lemma.** The degenerate case `f (z n) = p` is
handled internally: along a subsequence the derivative vanishes, and otherwise
the images stay off `p` and the core lemma applies. The arcs are simple compact
arcs in the sense of `IsParametrizedArc`; no reparametrization hypothesis is
carried. -/
theorem tangent_cone_im_eq_zero_of_finite_union
    {f : ℂ → ℂ} {p lam : ℂ}
    {ι : Type} [Fintype ι] [Nonempty ι]
    {γ : ι → ℝ → ℂ} {v : ι → ℂ}
    (hparam : ∀ i, IsParametrizedArc (γ i) p)
    (hγ : ∀ i, HasDerivAt (γ i) (v i) 0)
    (hv : ∀ i, v i ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p)
    {J : Set ℂ} (hJ : J ⊆ ⋃ i, γ i '' Set.Icc (-1 : ℝ) 1)
    (hJf : Set.MapsTo f J J)
    {z : ℕ → ℂ} (hzJ : ∀ n, z n ∈ J) (hz : Tendsto z atTop (𝓝 p)) (hz0 : ∀ n, z n ≠ p)
    (hsame : ∀ i j, ∃ r : ℝ, v i = (r : ℂ) * v j) :
    lam.im = 0 := by
  rcases deriv_eq_zero_or_eventually_ne hder hp hz hz0 with hlam | hfin
  · simp [hlam]
  · obtain ⟨φ, hφ, hφne⟩ :=
      Nat.exists_strictMono_subsequence (Filter.frequently_atTop'.mp hfin.frequently)
    exact tangent_cone_im_eq_zero_of_finite_union_core hparam hγ hv hder hp hJ hJf
      (fun n => hzJ (φ n)) (hz.comp hφ.tendsto_atTop) (fun n => hz0 (φ n)) hφne hsame

/-- **Tangent obstruction, contradiction form.** If a set `J` lies on one simple
arc through `p`, is forward-invariant under `f`, and accumulates at `p` from
off `p`, then `f'(p)` is real. Hence a non-real derivative forbids such a `J` on
a single curve. This packages the finite-union lemma for the `no_curve` route. -/
theorem not_mapsTo_of_nonreal_deriv
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {p v lam : ℂ} {J : Set ℂ}
    (harc : IsParametrizedArc γ p) (hγ : HasDerivAt γ v 0) (hv : v ≠ 0)
    (hder : HasDerivAt f lam p) (hp : f p = p) (hlam : lam.im ≠ 0)
    (hJ : J ⊆ γ '' Set.Icc (-1 : ℝ) 1) (hJf : Set.MapsTo f J J)
    (hacc : ∃ z : ℕ → ℂ, (∀ n, z n ∈ J) ∧ (∀ n, z n ≠ p) ∧ Tendsto z atTop (𝓝 p)) :
    False := by
  obtain ⟨z, hzJ, hz0, hz⟩ := hacc
  have hreal : lam.im = 0 :=
    tangent_cone_im_eq_zero_of_finite_union
      (f := f) (p := p) (lam := lam) (ι := Unit)
      (γ := fun _ => γ) (v := fun _ => v)
      (fun _ => harc) (fun _ => hγ) (fun _ => hv) hder hp
      (J := J) (by intro x hx; exact Set.mem_iUnion.mpr ⟨(), hJ hx⟩) hJf hzJ hz hz0
      (fun _ _ => ⟨1, by simp⟩)
  exact hlam hreal

/-- **`no_curve_subset_cM`, reduced to its geometric inputs.** The tangent
obstruction says that the following package cannot exist: a simple arc `γ`
through a point `p`, a map `f` fixing `p` with non-real derivative, and a set
`J ⊆ Filled32 cM` on the arc, invariant under `f`, accumulating at `p`.
Consequently `Filled32 cM` lies on no single `C^∞` curve.

The remaining formalization work is to *exhibit* this package for `Filled32 cM`:
the branch set must accumulate at the repelling fixed point `c̄_M` (a dynamical
fact), and a local simple arc must be extracted from the curve at that point
(regularity of the curve). This theorem makes the reduction machine-checked and
names exactly what is missing. -/
theorem no_curve_subset_cM_of_geometric_inputs
    (h : ∃ (p v lam : ℂ) (γ : ℝ → ℂ) (f : ℂ → ℂ) (J : Set ℂ),
      J ⊆ Filled32 cM ∧ IsParametrizedArc γ p ∧ HasDerivAt γ v 0 ∧ v ≠ 0 ∧
      HasDerivAt f lam p ∧ f p = p ∧ lam.im ≠ 0 ∧
      J ⊆ γ '' Set.Icc (-1 : ℝ) 1 ∧ Set.MapsTo f J J ∧
      ∃ z : ℕ → ℂ, (∀ n, z n ∈ J) ∧ (∀ n, z n ≠ p) ∧ Tendsto z atTop (𝓝 p)) :
    ¬ ∃ γ' : ℝ → ℂ, ContDiff ℝ ⊤ γ' ∧ Filled32 cM ⊆ Set.range γ' := by
  obtain ⟨p, v, lam, γ, f, J, -, harc, hγ, hv, hder, hp, hlam, hJarc, hJf, hacc⟩ := h
  exact fun _ => not_mapsTo_of_nonreal_deriv harc hγ hv hder hp hlam hJarc hJf hacc

/-- The exact Misiurewicz parameter `c_M = 3/2 - (3 sqrt 3 / 2) i`. -/
def cM : ℂ := (3 / 2 : ℝ) - ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I

/-- The fixed point `cbar_M = 3/2 + (3 sqrt 3 / 2) i`. -/
def cMfixed : ℂ := (3 / 2 : ℝ) + ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I

/-- The multiplier `(3 sqrt 3 / 2) e^{i pi/6} = 9/4 + i (3 sqrt 3 / 4)`. -/
def cMmult : ℂ := (9 / 4 : ℝ) + ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) * I

lemma cMmult_im_ne_zero : cMmult.im ≠ 0 := by
  simp [cMmult]

/-- `cMfixed = 3/2 + i 3√3/2` is non-real, hence lies in the slit plane. -/
lemma cMfixed_im_ne_zero : cMfixed.im ≠ 0 := by
  have h : cMfixed.im = 3 * Real.sqrt 3 / 2 := by simp [cMfixed]
  rw [h]; positivity

/-- The fixed point lies in the slit plane, so the log branch is holomorphic
there. -/
lemma cMfixed_mem_slitPlane : cMfixed ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr cMfixed_im_ne_zero

/-- If `z` is non-real, so is its principal square root. (Used to show the
multiplier at `cMfixed` is non-real without evaluating `z^(1/2)` explicitly.) -/
lemma cpow_half_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    (z ^ ((1 : ℂ) / 2)).im ≠ 0 := by
  intro h
  set w : ℂ := z ^ ((1 : ℂ) / 2) with hw
  have hsq : z = w ^ 2 := by
    have hh := Complex.cpow_nat_mul z 2 ((1 : ℂ) / 2)
    have h2 : ((2 : ℕ) : ℂ) * ((1 : ℂ) / 2) = 1 := by norm_num
    rw [h2, Complex.cpow_one] at hh
    rw [hw]
    exact hh
  have hw' : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using h
  rw [hsq, hw'] at hz
  exact hz (by rw [← Complex.ofReal_pow, Complex.ofReal_im])

/-- The derivative of the log branch at `cMfixed`, `(3/2) cMfixed^(1/2)`, is
non-real: its imaginary part is `3√3/4`. This is the multiplier that the
tangent obstruction rules out. -/
lemma cMmult_deriv_im_ne_zero :
    (((3 / 2 : ℂ) * cMfixed ^ ((1 : ℂ) / 2))).im ≠ 0 := by
  have h3 : ((3 / 2 : ℂ)).im = 0 := by norm_num
  have h3r : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
  rw [Complex.mul_im, h3, h3r, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (cpow_half_im_ne_zero cMfixed_im_ne_zero)

/-- At `c_M`, the exact multiplier has no nonzero real invariant line. -/
theorem cM_no_real_tangent {z : ℂ} (hz : z ≠ 0) :
    cMmult * z ∉ Submodule.span ℝ ({z} : Set ℂ) :=
  no_real_tangent_of_im_ne_zero hz cMmult_im_ne_zero

/-! ## Proposition 4: the `ω`-symmetry and no single analytic arc -/

/-- The primitive cube root of unity `ω = -1/2 + (√3/2)i = e^{2πi/3}`, the
`120°` rotation. -/
def omega : ℂ := (-(1 / 2) : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- `ω.im = √3/2 ≠ 0`, so `ω` is a non-real rotation. -/
lemma omega_im_ne_zero : omega.im ≠ 0 := by
  have h : omega.im = Real.sqrt 3 / 2 := by simp [omega]
  rw [h]
  exact div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

/-- `ω^2 + ω + 1 = 0` (the cyclotomic relation). -/
lemma omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  rw [Complex.ext_iff]
  constructor <;>
    simp [omega, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- `ω^3 = 1`: the cube of the rotation is the identity. -/
lemma omega_cube : omega ^ 3 = 1 := by
  have hfac : omega ^ 3 - 1 = (omega - 1) * (omega ^ 2 + omega + 1) := by ring
  have hzero : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
    rw [omega_sq_add, mul_zero]
  exact sub_eq_zero.mp (show omega ^ 3 - 1 = 0 by rw [hfac, hzero])

/-- **Proposition 4, linear core.** The `120°` rotation has no nonzero real
invariant line. -/
lemma omega_no_real_tangent {z : ℂ} (hz : z ≠ 0) :
    omega * z ∉ Submodule.span ℝ ({z} : Set ℂ) :=
  no_real_tangent_of_im_ne_zero hz omega_im_ne_zero

/-- **Proposition 4, symmetry.** The `(3,2)` correspondence is invariant under
the `120°` rotation: `Branch32 c (ω z) w ↔ Branch32 c z w`. -/
theorem branch32_rotate {c z w : ℂ} :
    Branch32 c (omega * z) w ↔ Branch32 c z w := by
  unfold Branch32
  rw [mul_pow, omega_cube, one_mul]

/-- `‖ω‖ = 1`: the cube root of unity is a rotation. -/
lemma norm_omega : ‖omega‖ = 1 := by
  have hcube : ‖omega‖ ^ 3 = 1 := by
    rw [← norm_pow, omega_cube, norm_one]
  have hfac : ‖omega‖ ^ 3 - 1 = (‖omega‖ - 1) * (‖omega‖ ^ 2 + ‖omega‖ + 1) := by ring
  have hzero : ‖omega‖ ^ 3 - 1 = 0 := by rw [hcube, sub_self]
  rw [hfac] at hzero
  have hpos : 0 < ‖omega‖ ^ 2 + ‖omega‖ + 1 := by
    nlinarith [sq_nonneg ‖omega‖, norm_nonneg omega]
  have hx1 : ‖omega‖ - 1 = 0 := (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)
  linarith

/-- **The filled set is `ω`-invariant.** `ω z ∈ K_c ↔ z ∈ K_c`: the branch values
of `z` and of `ω z` are the same (`branch32_rotate`), so the orbits agree after
one shift. This is the first ingredient of the symmetry route to
`no_curve_subset_cM`. -/
theorem omega_Filled32 (c z : ℂ) :
    omega * z ∈ Filled32 c ↔ z ∈ Filled32 c := by
  have hnorm : ‖omega‖ = 1 := norm_omega
  constructor
  · rintro ⟨u, h0, horb, M, hM⟩
    let v : ℕ → ℂ := fun n => Nat.rec z (fun k _ => u (k + 1)) n
    refine ⟨v, rfl, ?_, M, ?_⟩
    · intro n
      cases n with
      | zero =>
          show Branch32 c z (u 1)
          rw [← branch32_rotate (c := c) (z := z)]
          simpa [h0] using horb 0
      | succ k =>
          show Branch32 c (u (k + 1)) (u (k + 2))
          simpa using horb (k + 1)
    · intro n
      cases n with
      | zero =>
          show ‖z‖ ≤ M
          have hz : ‖z‖ = ‖omega * z‖ := by rw [norm_mul, hnorm, one_mul]
          rw [hz, ← h0]
          exact hM 0
      | succ k =>
          show ‖u (k + 1)‖ ≤ M
          exact hM (k + 1)
  · rintro ⟨v, h0, horb, M, hM⟩
    let u : ℕ → ℂ := fun n => Nat.rec (omega * z) (fun k _ => v (k + 1)) n
    refine ⟨u, rfl, ?_, M, ?_⟩
    · intro n
      cases n with
      | zero =>
          show Branch32 c (omega * z) (v 1)
          rw [branch32_rotate (c := c) (z := z)]
          simpa [h0] using horb 0
      | succ k =>
          show Branch32 c (v (k + 1)) (v (k + 2))
          simpa using horb (k + 1)
    · intro n
      cases n with
      | zero =>
          show ‖omega * z‖ ≤ M
          rw [norm_mul, hnorm, one_mul, ← h0]
          exact hM 0
      | succ k =>
          show ‖v (k + 1)‖ ≤ M
          exact hM (k + 1)

/-! ## The Glynn set is a subset of the Julia set -/

/-- The plus branch `z ↦ c + sqrt(z^3)` (cube-then-root) is a selection of the
(3,2) correspondence: `(c + sqrt(z^3) - c)^2 = z^3`. This is the branch drawn by
the cube-then-root renderers, i.e. the Glynn map `g_c`. -/
theorem plus_branch (c z : ℂ) :
    Branch32 c z (c + Complex.sqrt (z ^ 3)) := by
  unfold Branch32
  rw [show c + Complex.sqrt (z ^ 3) - c = Complex.sqrt (z ^ 3) by ring]
  exact sqrt_sq (z ^ 3)

/-- The Glynn (principal-root) set at `c`: points whose forward orbit under the
branch `z ↦ c + sqrt(z^3)` is defined and bounded. This is `G_c` of the paper. -/
def GlynnSet (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = z ∧
      (∀ n, u (n + 1) = c + Complex.sqrt (u n ^ 3)) ∧
      ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M}

/-- **The Glynn set is a subset of the filled Julia set.** A bounded orbit of the
branch `z ↦ c + sqrt(z^3)` is a bounded forward orbit of the correspondence,
because the branch is a selection of the correspondence (`plus_branch`). -/
theorem GlynnSet_subset_Filled32 (c : ℂ) : GlynnSet c ⊆ Filled32 c := by
  rintro z ⟨u, h0, horb, hbdd⟩
  refine ⟨u, h0, ?_, hbdd⟩
  intro n
  rw [horb n]
  exact plus_branch c (u n)

/-- **The Glynn set is a subset of the Julia set at the Misiurewicz point.**
At `c_M` the filled set equals its boundary (`J = K`, Siqueira 2025b, Thm 7.3),
so `G_{c_M} ⊆ K_{c_M} = J_{c_M}`. The hypothesis `hJK` is Siqueira's theorem,
stated as an assumption; the branch-selection step is proved. -/
theorem GlynnSet_subset_Julia (hJK : Filled32 cM = frontier (Filled32 cM)) :
    GlynnSet cM ⊆ frontier (Filled32 cM) := by
  rw [← hJK]
  exact GlynnSet_subset_Filled32 cM

/-- **Empty interior.** If the filled set has empty interior, then so does the
Glynn set, by monotonicity of interior along `G_c ⊆ K_c`. This is the correct
"topological thinness" half of the fractal claim. The hypothesis `int K = ∅` is
**not** a published theorem for this correspondence: Siqueira 2025b Remark 2.2
notes only that *polynomial* filled sets have empty interior and that
correspondence examples need not, so it is carried as a hypothesis, not an
axiom. -/
theorem GlynnSet_interior_empty (h : interior (Filled32 cM) = ∅) :
    interior (GlynnSet cM) = ∅ := by
  have hmono : interior (GlynnSet cM) ⊆ interior (Filled32 cM) :=
    interior_mono (GlynnSet_subset_Filled32 cM)
  rw [h] at hmono
  exact bot_unique hmono

/-- **Topological thinness of the Glynn set.** Conditional on the
Hurewicz–Wallman theorem (`hMU`: a subset of `ℂ ≅ ℝ²` with empty interior has
small inductive dimension ≤ 1 --- the "empty interior ⇒ dimension ≤ n−1"
direction, not the Lebesgue/Brouwer lower bound `ind(ℝ²) ≥ 2`, and not in
mathlib) and on the filled set having empty interior (`h`, an unproved
hypothesis for this correspondence, not a citation), the Glynn set at `c_M`
has small inductive dimension ≤ 1. The deep theorem is carried as a hypothesis,
exactly like Siqueira's `J = K`; the reduction from the empty interior is
formalized. -/
theorem GlynnSet_ind_le_one
    (hMU : ∀ {A : Set ℂ}, interior A = ∅ → smallInductiveDimension A ≤ 1)
    (h : interior (Filled32 cM) = ∅) :
    smallInductiveDimension (GlynnSet cM) ≤ 1 :=
  hMU (GlynnSet_interior_empty h)

/-! ### The easy direction of `ind(ℝ²) = 2` -/

/-- The inclusion of a subset into a superset of `ℂ` is inducing. -/
theorem subset_inclusion_inducing {S T : Set ℂ} (h : S ⊆ T) :
    Topology.IsInducing (fun x : S => (⟨x.1, h x.2⟩ : T)) := by
  refine (Topology.IsInducing.of_comp_iff (Topology.IsInducing.subtypeVal (t := T))).mp ?_
  change Topology.IsInducing (fun x : S => (x : ℂ))
  exact Topology.IsInducing.subtypeVal (t := S)

/-- Small inductive dimension does not increase along set inclusion in `ℂ`:
`S ⊆ T` and `HasSmallInductiveDimensionLE T n` give `HasSmallInductiveDimensionLE S n`. -/
theorem smallInductiveDimensionLE_of_subset {S T : Set ℂ} (h : S ⊆ T) {n : ℕ}
    (hle : HasSmallInductiveDimensionLE T n) : HasSmallInductiveDimensionLE S n :=
  (subset_inclusion_inducing h).hasSmallInductiveDimensionLE hle

/-- **The easy direction of `ind(ℝ²) = 2`.** If every nonempty open subset of
`ℂ ≅ ℝ²` fails to have dimension `≤ 1` --- i.e. `ind U ≥ 2`, the *easy* half of
Lebesgue's covering theorem, carried as hypothesis `hopen` (the hard half is
`ind(ℝ²) ≤ 2`) --- then a subset of dimension `≤ 1` has empty interior. This is
the converse of the Hurewicz--Wallman input `hMU`, so the two together give
`ind A ≤ 1 ↔ interior A = ∅` for subsets of `ℂ`, and `ind(G_{c_M}) ≤ 1 < 2 ≤
ind(ℂ)`. -/
theorem interior_eq_empty_of_ind_le_one
    (hopen : ∀ {U : Set ℂ}, IsOpen U → U.Nonempty → ¬ HasSmallInductiveDimensionLE U 1)
    {A : Set ℂ} (hle : HasSmallInductiveDimensionLE A 1) :
    interior A = ∅ := by
  by_contra hne
  have hnonempty : (interior A).Nonempty := by
    simpa [Set.nonempty_iff_ne_empty] using hne
  have hle' : HasSmallInductiveDimensionLE (interior A) 1 :=
    smallInductiveDimensionLE_of_subset (interior_subset (s := A)) hle
  exact hopen isOpen_interior hnonempty hle'

#print axioms GlynnDimension.subset_inclusion_inducing
#print axioms GlynnDimension.smallInductiveDimensionLE_of_subset
#print axioms GlynnDimension.interior_eq_empty_of_ind_le_one

/-! ## Heredity and monotonicity for the Glynn set -/

/-- **Heredity of the Hausdorff property.** The Glynn set is a subset of `ℂ`,
so it is a Hausdorff (T2) space in the subspace topology. -/
theorem GlynnSet_t2Space (c : ℂ) : T2Space (GlynnSet c) := inferInstance

/-- **Monotonicity against the filled set.** `G_c ⊆ K_c` gives
`dimH (GlynnSet c) ≤ dimH (Filled32 c)`; the Glynn set never has larger
Hausdorff dimension than the filled Julia set. -/
theorem dimH_GlynnSet_le_Filled32 (c : ℂ) :
    dimH (GlynnSet c) ≤ dimH (Filled32 c) :=
  dimH_mono (GlynnSet_subset_Filled32 c)

/-- **Monotonicity against the Julia set at the Misiurewicz point.** With
`J = K` at `c_M` (Siqueira), `dimH (GlynnSet cM) ≤ dimH (frontier (Filled32 cM))`.
The Julia-set bound needs the `J = K` hypothesis because in general `G_c` is a
subset of the filled set `K_c`, not of its boundary `J_c`. -/
theorem dimH_GlynnSet_le_Julia
    (hJK : Filled32 cM = frontier (Filled32 cM)) :
    dimH (GlynnSet cM) ≤ dimH (frontier (Filled32 cM)) :=
  dimH_mono (GlynnSet_subset_Julia hJK)

/-! ## Complete invariance of the Glynn set -/

/-- The Glynn map `g_c z = c + sqrt(z^3)` (the principal-root branch). -/
def glynnMap (c z : ℂ) : ℂ := c + Complex.sqrt (z ^ 3)

/-- **Complete invariance.** The Glynn set is completely invariant under the
branch `g_c`: `z ∈ GlynnSet c` iff `glynnMap c z ∈ GlynnSet c`. Hence `G_c` is
a union of grand orbits. -/
theorem GlynnSet_completely_invariant (c z : ℂ) :
    z ∈ GlynnSet c ↔ glynnMap c z ∈ GlynnSet c := by
  constructor
  · rintro ⟨u, h0, horb, hbdd⟩
    refine ⟨fun n => u (n + 1), ?_, ?_, ?_⟩
    · simpa [glynnMap, h0] using horb 0
    · intro n; exact horb (n + 1)
    · rcases hbdd with ⟨M, hM⟩; exact ⟨M, fun n => hM (n + 1)⟩
  · rintro ⟨v, h0v, horbv, hbddv⟩
    let u : ℕ → ℂ := Nat.rec z (fun n _ => v n)
    refine ⟨u, rfl, ?_, ?_⟩
    · intro n
      cases n with
      | zero => simpa [u, glynnMap] using h0v
      | succ m => simpa [u] using horbv m
    · rcases hbddv with ⟨M, hM⟩
      refine ⟨max ‖z‖ M, ?_⟩
      intro n
      cases n with
      | zero => simp [u]
      | succ m => simpa [u] using le_trans (hM m) (le_max_right ‖z‖ M)

/-- The cube-then-root branch is invariant under the `120°` rotation:
`g_c (ω z) = g_c z`, because `(ω z)^3 = z^3`. This identity is specific to the
cube-then-root branch; the log branch `c + exp ((3/2) * log z)` does not have
it (`ℓ 1 = c + 1` but `ℓ ω = c - 1`). -/
theorem glynnMap_rotate (c z : ℂ) : glynnMap c (omega * z) = glynnMap c z := by
  unfold glynnMap
  rw [mul_pow, omega_cube, one_mul]

/-- **Rotation invariance of the Glynn set.** `ω z ∈ G_c ↔ z ∈ G_c`. The proof
is the complete-invariance chain: `ω z ∈ G ↔ g (ω z) ∈ G ↔ g z ∈ G ↔ z ∈ G`. -/
theorem GlynnSet_rotate (c z : ℂ) :
    omega * z ∈ GlynnSet c ↔ z ∈ GlynnSet c := by
  rw [GlynnSet_completely_invariant, glynnMap_rotate, ← GlynnSet_completely_invariant]

/-- **Orbit-shift under ω.** Because `g_c (ω z) = g_c z`, the orbit of `ω z`
coincides with the orbit of `z` from step 1 onward: `(g_c)^[n+1] (ω z) =
(g_c)^[n+1] z` for every `n`. This is the three-fold symmetry behind the
six-fold area certificate at `c = -0.2` (three rotations, doubled by
conjugation at real `c`). -/
theorem glynnMap_iterate_rotate (c z : ℂ) (n : ℕ) :
    (glynnMap c)^[n + 1] (omega * z) = (glynnMap c)^[n + 1] z := by
  rw [Function.iterate_succ_apply, glynnMap_rotate c z, ← Function.iterate_succ_apply]

/-- **The Glynn set at `c = 0` is the closed unit disk.** For `g_0 z = sqrt (z^3)`
we have `‖g_0 z‖ = ‖z‖^(3/2)`, so the orbit is bounded iff `‖z‖ ≤ 1`. This is
the one parameter at which `G_c` is a multiplicative monoid. The escape
direction uses only `‖u (n+1)‖^2 = ‖u n‖^3`: once `a n ≥ r > 1`, the squares
grow by the factor `r`. -/
theorem GlynnSet_zero_eq_closedBall :
    GlynnSet 0 = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨u, h0, horb, M, hM⟩
    set a : ℕ → ℝ := fun n => ‖u n‖ with ha
    have ha0 : a 0 = ‖z‖ := by simp [ha, h0]
    have hsq : ∀ n, a (n + 1) ^ 2 = a n ^ 3 := by
      intro n
      have h : u (n + 1) = Complex.sqrt ((u n) ^ 3) := by
        simpa using horb n
      calc
        a (n + 1) ^ 2 = ‖u (n + 1)‖ ^ 2 := rfl
        _ = ‖Complex.sqrt ((u n) ^ 3)‖ ^ 2 := by rw [h]
        _ = ‖(u n) ^ 3‖ := by rw [← Complex.norm_pow, sqrt_sq]
        _ = a n ^ 3 := by rw [Complex.norm_pow]
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    by_contra hle
    have hle : (1 : ℝ) < ‖z‖ := not_le.mp hle
    have hge : ∀ n, ‖z‖ ≤ a n := by
      intro n
      induction n with
      | zero => simp [ha0]
      | succ n ih =>
        have hn : 0 ≤ a n := norm_nonneg _
        have h1 : (Real.sqrt ‖z‖ * a n) ^ 2 ≤ a (n + 1) ^ 2 := by
          rw [hsq n]
          have hsqr : (Real.sqrt ‖z‖) ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg z)
          nlinarith [ih, hn, hsqr]
        have h2 : Real.sqrt ‖z‖ * a n ≤ a (n + 1) := by
          have h3 : 0 ≤ Real.sqrt ‖z‖ * a n := by positivity
          have h4 : 0 ≤ a (n + 1) := norm_nonneg _
          have := sq_le_sq.mp h1
          rwa [abs_of_nonneg h3, abs_of_nonneg h4] at this
        have h3 : Real.sqrt ‖z‖ * ‖z‖ ≤ Real.sqrt ‖z‖ * a n :=
          mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
        have h4 : ‖z‖ ≤ Real.sqrt ‖z‖ * ‖z‖ := by
          have h5 : 1 ≤ Real.sqrt ‖z‖ := Real.one_le_sqrt.mpr (le_of_lt hle)
          nlinarith [h5, hle]
        nlinarith [h2, h3, h4]
    have hpow : ∀ n, ‖z‖ ^ (n + 2) ≤ a n ^ 2 := by
      intro n
      induction n with
      | zero => rw [ha0]
      | succ n ih =>
        have h1 : ‖z‖ * a n ^ 2 ≤ a (n + 1) ^ 2 := by
          rw [hsq n]
          nlinarith [hge n, norm_nonneg (u n)]
        calc
          ‖z‖ ^ (n + 1 + 2) = ‖z‖ ^ (n + 2) * ‖z‖ := by
            rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ]
          _ ≤ a n ^ 2 * ‖z‖ :=
            mul_le_mul_of_nonneg_right ih (le_of_lt (by linarith : (0 : ℝ) < ‖z‖))
          _ ≤ a (n + 1) ^ 2 := by rw [mul_comm]; exact h1
    have htend : Tendsto (fun n : ℕ => ‖z‖ ^ (n + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hle).comp (tendsto_add_atTop_nat 2)
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop (M ^ 2))).exists
    have h1 : M ^ 2 < a n ^ 2 := lt_of_lt_of_le hn (hpow n)
    have h2 : M < a n := by nlinarith [norm_nonneg (u n), hM n]
    linarith [hM n]
  · intro hz
    let u : ℕ → ℂ := fun n => Nat.rec z (fun _ w => Complex.sqrt (w ^ 3)) n
    refine ⟨u, rfl, ?_, 1, ?_⟩
    · intro n
      simp [u]
    · intro n
      induction n with
      | zero => simpa [u, Metric.mem_closedBall, dist_eq_norm] using hz
      | succ n ih =>
        have hsq : ‖u (n + 1)‖ ^ 2 = ‖u n‖ ^ 3 := by
          rw [show u (n + 1) = Complex.sqrt ((u n) ^ 3) by rfl]
          rw [← Complex.norm_pow, sqrt_sq, Complex.norm_pow]
        have h1 : ‖u (n + 1)‖ ^ 2 ≤ 1 := by
          rw [hsq]
          exact pow_le_one₀ (norm_nonneg (u n)) ih
        nlinarith [norm_nonneg (u (n + 1))]

/-! ## Paper III (ETDS note): additional formalizations -/

/-- **Lemma 2.2 (complete invariance).** `z ∈ K_c ↔ f_c(z) ∩ K_c ≠ ∅`. -/
theorem Filled32_completely_invariant (c z : ℂ) :
    z ∈ Filled32 c ↔ ∃ w, Branch32 c z w ∧ w ∈ Filled32 c := by
  constructor
  · rintro ⟨u, h0, hb, M, hM⟩
    refine ⟨u 1, ?_, fun n => u (n + 1), rfl, fun n => hb (n + 1), M, fun n => hM (n + 1)⟩
    have := hb 0
    rwa [h0] at this
  · rintro ⟨w, hzw, u, h0, hb, M, hM⟩
    refine ⟨fun n => match n with | 0 => z | k + 1 => u k, rfl, ?_, max ‖z‖ M, ?_⟩
    · intro n
      cases n with
      | zero => show Branch32 c z (u 0); rw [h0]; exact hzw
      | succ k => exact hb k
    · intro n
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact (hM k).trans (le_max_right _ _)

lemma norm_cM_eq_three : ‖cM‖ = 3 := by
  have h : ‖cM‖ ^ 2 = 9 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [cM]
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
      rw [← sq]; exact Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg cM]

/-- **Lemma 3.1, eq. (5).** On `‖x‖ ≤ 4`, `‖x - c_M‖ ≤ 7`. -/
theorem norm_sub_cM_le_seven {x : ℂ} (hx : ‖x‖ ≤ 4) : ‖x - cM‖ ≤ 7 := by
  have := norm_sub_le x cM
  rw [norm_cM_eq_three] at this
  linarith

theorem seven_rpow_third_lt_two : (7 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
  have hx3 : ((7 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  push_neg at h
  have h8 : (2 : ℝ) ^ 3 ≤ ((7 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h 3
  rw [hx3] at h8
  norm_num at h8

theorem two_div_seven_rpow_third_gt_one : (1 : ℝ) < 2 / (7 : ℝ) ^ ((1 : ℝ) / 3) :=
  (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr seven_rpow_third_lt_two

/-- **Theorem 4.3 core (ω-symmetry route).** A simple differentiable arc through
`0` with nonzero tangent cannot contain an `ω`-invariant set in which `0` is a
limit of nonzero points. -/
theorem no_parametrized_arc_of_omega_invariant
    {γ : ℝ → ℂ} {v : ℂ} {K : Set ℂ}
    (harc : IsParametrizedArc γ 0) (hd : HasDerivAt γ v 0) (hv : v ≠ 0)
    (hK : K ⊆ γ '' Set.Icc (-1 : ℝ) 1) (hω : ∀ z ∈ K, omega * z ∈ K)
    {z : ℕ → ℂ} (hzK : ∀ n, z n ∈ K) (hzne : ∀ n, z n ≠ 0)
    (hz0 : Tendsto z atTop (𝓝 0)) : False := by
  have hγ0 : γ 0 = 0 := harc.1
  obtain ⟨φ₁, σ₁, t₁, hφ₁, hσ₁, hγ₁, ht₁pos, ht₁⟩ :=
    harc.exists_reparam (fun n => hK (hzK n)) hz0 hzne
  have homne : omega ≠ 0 := by
    intro h
    have := norm_omega
    rw [h, norm_zero] at this
    norm_num at this
  have hwK : ∀ n, omega * z (φ₁ n) ∈ γ '' Set.Icc (-1 : ℝ) 1 :=
    fun n => hK (hω _ (hzK _))
  have hwne : ∀ n, omega * z (φ₁ n) ≠ 0 := fun n => mul_ne_zero homne (hzne _)
  have hw0 : Tendsto (fun n => omega * z (φ₁ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => z (φ₁ n)) atTop (𝓝 0) := hz0.comp hφ₁.tendsto_atTop
    simpa using h1.const_mul omega
  obtain ⟨φ₂, σ₂, t₂, hφ₂, hσ₂, hγ₂, ht₂pos, ht₂⟩ :=
    harc.exists_reparam hwK hw0 hwne
  have s₂ := secant_direction_tendsto_signed hd hv hσ₂ ht₂pos ht₂
  have s₁ := secant_direction_tendsto_signed hd hv hσ₁
    (t := fun n => t₁ (φ₂ n)) (fun n => ht₁pos (φ₂ n)) (ht₁.comp hφ₂.tendsto_atTop)
  have s₁' := s₁.const_mul omega
  have heq : (fun n => omega * ((γ (t₁ (φ₂ n)) - γ 0) / ‖γ (t₁ (φ₂ n)) - γ 0‖)) =
      fun n => (γ (t₂ n) - γ 0) / ‖γ (t₂ n) - γ 0‖ := by
    funext n
    simp only [hγ0, hγ₁, hγ₂, sub_zero]
    rw [norm_mul, norm_omega, one_mul]
    ring
  rw [heq] at s₁'
  have huniq := tendsto_nhds_unique s₁' s₂
  have hn : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hv).ne'
  have h1 : omega * ((σ₁ : ℂ) * v) = (σ₂ : ℂ) * v := by
    have e1 : omega * ((σ₁ : ℂ) * v / (‖v‖ : ℂ)) * (‖v‖ : ℂ) = omega * ((σ₁ : ℂ) * v) := by
      field_simp
    have e2 : (σ₂ : ℂ) * v / (‖v‖ : ℂ) * (‖v‖ : ℂ) = (σ₂ : ℂ) * v := by
      field_simp
    calc omega * ((σ₁ : ℂ) * v)
        = omega * ((σ₁ : ℂ) * v / (‖v‖ : ℂ)) * (‖v‖ : ℂ) := e1.symm
      _ = (σ₂ : ℂ) * v / (‖v‖ : ℂ) * (‖v‖ : ℂ) := by rw [huniq]
      _ = (σ₂ : ℂ) * v := e2
  have hs : (σ₁ : ℂ) * σ₁ = 1 := by
    rcases hσ₁ with rfl | rfl <;> norm_num
  have hfin : omega * v = (((σ₁ * σ₂ : ℝ)) : ℂ) * v := by
    push_cast
    linear_combination (σ₁ : ℂ) * h1 - (omega * v) * hs
  apply omega_no_real_tangent hv
  rw [Submodule.mem_span_singleton]
  refine ⟨σ₁ * σ₂, ?_⟩
  rw [Complex.real_smul]
  exact hfin.symm

/-- **Theorem 4.3 (no analytic arc).** If `K_c ⊆ γ([-1,1])` for a simple arc
through `0` with nonzero tangent, then `0` is isolated in `K_c`. -/
theorem no_parametrized_arc_Filled32
    {γ : ℝ → ℂ} {v : ℂ} {c : ℂ}
    (harc : IsParametrizedArc γ 0) (hd : HasDerivAt γ v 0) (hv : v ≠ 0)
    (hK : Filled32 c ⊆ γ '' Set.Icc (-1 : ℝ) 1)
    {z : ℕ → ℂ} (hzK : ∀ n, z n ∈ Filled32 c) (hzne : ∀ n, z n ≠ 0)
    (hz0 : Tendsto z atTop (𝓝 0)) : False :=
  no_parametrized_arc_of_omega_invariant harc hd hv hK
    (fun z hz => (omega_Filled32 c z).mpr hz) hzK hzne hz0

/-- **Lemma 5.2.** The backward orbit `Q` of `0`: points reaching `0` in finitely
many steps. -/
def PreimageZero (c : ℂ) : Set ℂ :=
  {z | ∃ (u : ℕ → ℂ) (n : ℕ), u 0 = z ∧ (∀ k < n, Branch32 c (u k) (u (k + 1))) ∧ u n = 0}

theorem zero_mem_PreimageZero (c : ℂ) : (0 : ℂ) ∈ PreimageZero c :=
  ⟨fun _ => 0, 0, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), rfl⟩

theorem PreimageZero_backward_invariant {c z w : ℂ}
    (hw : w ∈ PreimageZero c) (hb : Branch32 c z w) : z ∈ PreimageZero c := by
  obtain ⟨u, n, h0, hu, hn⟩ := hw
  refine ⟨fun k => match k with | 0 => z | k + 1 => u k, n + 1, rfl, ?_, hn⟩
  intro k hk
  cases k with
  | zero => show Branch32 c z (u 0); rw [h0]; exact hb
  | succ k => exact hu k (by omega)

theorem PreimageZero_subset_Filled32 {c : ℂ} (h0 : (0 : ℂ) ∈ Filled32 c) :
    PreimageZero c ⊆ Filled32 c := by
  have key : ∀ (n : ℕ) (z : ℂ) (u : ℕ → ℂ), u 0 = z →
      (∀ k < n, Branch32 c (u k) (u (k + 1))) → u n = 0 → z ∈ Filled32 c := by
    intro n
    induction n with
    | zero =>
        intro z u hz _ hn
        rw [← hz, hn]; exact h0
    | succ n ih =>
        intro z u hz hb hn
        refine (Filled32_completely_invariant c z).mpr ⟨u 1, ?_, ?_⟩
        · have := hb 0 (by omega)
          rwa [hz] at this
        · exact ih (u 1) (fun k => u (k + 1)) rfl (fun k hk => hb (k + 1) (by omega)) hn
  rintro z ⟨u, n, hz, hb, hn⟩
  exact key n z u hz hb hn

/-- **Theorem 5.3 constants.** `λ(s) = 3 (2/3)^s 7^(-s/3)`. -/
def poincareLowerBase (s : ℝ) : ℝ := 3 * (2 / 3 : ℝ) ^ s * (7 : ℝ) ^ (-s / 3)

theorem poincareLowerBase_one : poincareLowerBase 1 = 2 / (7 : ℝ) ^ ((1 : ℝ) / 3) := by
  unfold poincareLowerBase
  rw [Real.rpow_one, show (-1 : ℝ) / 3 = -(1 / 3) by norm_num, Real.rpow_neg (by norm_num)]
  ring

theorem one_lt_poincareLowerBase_one : 1 < poincareLowerBase 1 := by
  rw [poincareLowerBase_one]; exact two_div_seven_rpow_third_gt_one

theorem continuous_poincareLowerBase : Continuous poincareLowerBase := by
  have h1 : Continuous fun s : ℝ => (2 / 3 : ℝ) ^ s :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (by norm_num))
  have h2 : Continuous fun s : ℝ => (7 : ℝ) ^ (-s / 3) :=
    continuous_const.rpow (continuous_id.neg.div_const 3) (fun _ => Or.inl (by norm_num))
  exact (continuous_const.mul h1).mul h2

/-- **Theorem 5.3, step 1.** There is `s₀ > 1` with `λ(s₀) > 1`. -/
theorem exists_abscissa_gt_one : ∃ s₀ : ℝ, 1 < s₀ ∧ 1 < poincareLowerBase s₀ := by
  have ev : ∀ᶠ s in 𝓝 (1 : ℝ), 1 < poincareLowerBase s :=
    continuous_poincareLowerBase.continuousAt.eventually
      (lt_mem_nhds one_lt_poincareLowerBase_one)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨1 + ε / 2, by linarith, h ?_⟩
  rw [Real.dist_eq, show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (by positivity)]
  linarith

/-- The weight identity `((2/3) r^(-1/3))^s = (2/3)^s r^(-s/3)`. -/
theorem weight_rpow {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ((2 / 3 : ℝ) * r ^ (-(1 : ℝ) / 3)) ^ s = (2 / 3 : ℝ) ^ s * r ^ (-s / 3) := by
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  congr 2
  ring

/-- **Theorem 5.3, step 2 (pointwise bound).** For `0 < r ≤ 7` and `s > 0`,
`3 ((2/3) r^(-1/3))^s ≥ λ(s)`. -/
theorem poincare_step_ge_base {r s : ℝ} (hr : 0 < r) (hr7 : r ≤ 7) (hs : 0 < s) :
    poincareLowerBase s ≤ 3 * ((2 / 3 : ℝ) * r ^ (-(1 : ℝ) / 3)) ^ s := by
  rw [weight_rpow hr, poincareLowerBase]
  have h1 : r ^ (s / 3) ≤ (7 : ℝ) ^ (s / 3) :=
    Real.rpow_le_rpow hr.le hr7 (by positivity)
  have h2 : (7 : ℝ) ^ (-s / 3) ≤ r ^ (-s / 3) := by
    rw [show -s / 3 = -(s / 3) by ring, Real.rpow_neg hr.le, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr _) h1
  have h3 : 0 < (2 / 3 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- **Theorem 5.3, step 3 (tree-sum growth).** If the weights sum to at least
`lam` on a forward-invariant set `Q`, then `S_n ≥ lam^n` on `Q`. -/
theorem poincare_tree_sum_ge_pow {Q : Set ℂ} {ψ : Fin 3 → ℂ → ℂ} {wt : Fin 3 → ℂ → ℝ}
    {S : ℕ → ℂ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hwt : ∀ x ∈ Q, ∀ k, 0 ≤ wt k x) (hψ : ∀ x ∈ Q, ∀ k, ψ k x ∈ Q)
    (hsum : ∀ x ∈ Q, lam ≤ ∑ k, wt k x)
    (hS0 : ∀ x, S 0 x = 1) (hS : ∀ n x, S (n + 1) x = ∑ k, wt k x * S n (ψ k x)) :
    ∀ n, ∀ x ∈ Q, lam ^ n ≤ S n x := by
  intro n
  induction n with
  | zero => intro x _; simp [hS0]
  | succ n ih =>
      intro x hx
      rw [hS, pow_succ]
      calc lam ^ n * lam ≤ lam ^ n * ∑ k, wt k x :=
            mul_le_mul_of_nonneg_left (hsum x hx) (pow_nonneg hlam n)
        _ = ∑ k, wt k x * lam ^ n := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
        _ ≤ ∑ k, wt k x * S n (ψ k x) :=
            Finset.sum_le_sum (fun k _ =>
              mul_le_mul_of_nonneg_left (ih _ (hψ x hx k)) (hwt x hx k))

/-- **Theorem 5.3, step 4 (divergence).** For `lam > 1` the partial sums diverge. -/
theorem poincare_tree_sum_diverges {Q : Set ℂ} {ψ : Fin 3 → ℂ → ℂ} {wt : Fin 3 → ℂ → ℝ}
    {S : ℕ → ℂ → ℝ} {lam : ℝ} (hlam : 1 < lam)
    (hwt : ∀ x ∈ Q, ∀ k, 0 ≤ wt k x) (hψ : ∀ x ∈ Q, ∀ k, ψ k x ∈ Q)
    (hsum : ∀ x ∈ Q, lam ≤ ∑ k, wt k x)
    (hS0 : ∀ x, S 0 x = 1) (hS : ∀ n x, S (n + 1) x = ∑ k, wt k x * S n (ψ k x))
    {x : ℂ} (hx : x ∈ Q) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, S n x) atTop atTop := by
  have hge := poincare_tree_sum_ge_pow (by linarith) hwt hψ hsum hS0 hS
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_mono (fun N => ?_) (tendsto_pow_atTop_atTop_of_one_lt hlam)
  have hnn : ∀ n ∈ Finset.range (N + 1), 0 ≤ S n x := fun n _ =>
    (pow_nonneg (by linarith) n).trans (hge n x hx)
  exact (hge N x hx).trans
    (Finset.single_le_sum (f := fun n => S n x) hnn (Finset.self_mem_range_succ N))

/-- **Theorem 5.5 (ii)-(iii), `c = 0` model.** -/
def zeroModelExponent : ℝ := Real.log 3 / Real.log (3 / 2)

theorem log_three_halves_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)

theorem zero_model_pressure_eq_zero :
    Real.log 3 - zeroModelExponent * Real.log (3 / 2) = 0 := by
  unfold zeroModelExponent
  rw [div_mul_cancel₀ _ log_three_halves_pos.ne']
  ring

theorem zero_model_simon_formula :
    zeroModelExponent = 1 + Real.log 2 / Real.log (3 / 2) := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hL := log_three_halves_pos.ne'
  unfold zeroModelExponent
  rw [h3]
  field_simp
  ring

theorem two_lt_zeroModelExponent : 2 < zeroModelExponent := by
  rw [zero_model_simon_formula]
  have : 1 < Real.log 2 / Real.log (3 / 2) :=
    (one_lt_div log_three_halves_pos).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  linarith

/-- **Proposition 7.3 (address IFS).** -/
theorem address_ifs_cover_iff {P q : ℝ} (hP : 1 < P) : 1 ≤ (q - 1) / (P - 1) ↔ P ≤ q := by
  rw [one_le_div (by linarith)]
  constructor <;> intro h <;> linarith

theorem address_ifs_32_union :
    Set.Icc (0 : ℝ) (4 / 3) ∪ Set.Icc (2 / 3) 2 = Set.Icc 0 2 := by
  ext x
  simp only [Set.mem_union, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    by_cases h : x ≤ 4 / 3
    · exact Or.inl ⟨h1, h⟩
    · push_neg at h
      exact Or.inr ⟨by linarith, h2⟩

theorem address_ifs_32_inter :
    Set.Icc (0 : ℝ) (4 / 3) ∩ Set.Icc (2 / 3) 2 = Set.Icc (2 / 3) (4 / 3) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩

/-- **Proposition 7.4 (target symmetry).** -/
def TargetSet (c : ℂ) : Set ℂ := {w | ∃ z ∈ Filled32 c, Branch32 c z w}

theorem branch32_target_reflect (c z w : ℂ) :
    Branch32 c z (2 * c - w) ↔ Branch32 c z w := by
  unfold Branch32
  have : (2 * c - w - c) ^ 2 = (w - c) ^ 2 := by ring
  rw [this]

theorem mem_TargetSet_reflect (c w : ℂ) : 2 * c - w ∈ TargetSet c ↔ w ∈ TargetSet c := by
  constructor
  · rintro ⟨z, hz, hb⟩
    refine ⟨z, hz, ?_⟩
    unfold Branch32 at hb ⊢
    convert hb using 1
    ring
  · rintro ⟨z, hz, hb⟩
    refine ⟨z, hz, ?_⟩
    unfold Branch32 at hb ⊢
    convert hb using 1
    ring

theorem target_sq_eq_iff (c w₁ w₂ : ℂ) :
    (w₁ - c) ^ 2 = (w₂ - c) ^ 2 ↔ w₁ = w₂ ∨ w₁ + w₂ = 2 * c := by
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

theorem target_self_inter_eq (c : ℂ) :
    TargetSet c ∩ {w | 2 * c - w ∈ TargetSet c} = TargetSet c := by
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, (mem_TargetSet_reflect c w).mpr h⟩⟩

end GlynnDimension

/-! ## Axiom audit -/

#print axioms GlynnDimension.branch32_to_branch64
#print axioms GlynnDimension.factor_four_six
#print axioms GlynnDimension.sqrt_sq
#print axioms GlynnDimension.minus_branch
#print axioms GlynnDimension.branch_label_zero
#print axioms GlynnDimension.branch_label_one
#print axioms GlynnDimension.branch_label_two
#print axioms GlynnDimension.branch_label_three
#print axioms GlynnDimension.branch64_even_or_odd
#print axioms GlynnDimension.im_eq_zero_of_mul_mem_real_span
#print axioms GlynnDimension.no_real_tangent_of_im_ne_zero
#print axioms GlynnDimension.tangent_cone_im_eq_zero
#print axioms GlynnDimension.norm_eq_one_of_tendsto_unit
#print axioms GlynnDimension.eq_or_eq_neg_of_smul_of_norm_eq_one
#print axioms GlynnDimension.tangent_cone_im_eq_zero_of_secant
#print axioms GlynnDimension.secant_direction_tendsto_signed
#print axioms GlynnDimension.secant_direction_tendsto
#print axioms GlynnDimension.tangent_cone_im_eq_zero_of_arc
#print axioms GlynnDimension.exists_subseq_mem_of_mem_finite_union
#print axioms GlynnDimension.deriv_eq_zero_of_seq_maps_to_fixed_point
#print axioms GlynnDimension.unit_direction_of_smul
#print axioms GlynnDimension.tangent_cone_im_eq_zero_of_two_arcs
#print axioms GlynnDimension.deriv_eq_zero_or_eventually_ne
#print axioms GlynnDimension.tangent_cone_im_eq_zero_of_finite_union_core
#print axioms GlynnDimension.tangent_cone_im_eq_zero_of_finite_union
#print axioms GlynnDimension.not_mapsTo_of_nonreal_deriv
#print axioms GlynnDimension.no_curve_subset_cM_of_geometric_inputs
#print axioms GlynnDimension.IsParametrizedArc.exists_reparam
#print axioms GlynnDimension.plus_branch
#print axioms GlynnDimension.GlynnSet_subset_Filled32
#print axioms GlynnDimension.GlynnSet_subset_Julia
#print axioms GlynnDimension.GlynnSet_interior_empty
#print axioms GlynnDimension.GlynnSet_ind_le_one
#print axioms GlynnDimension.GlynnSet_t2Space
#print axioms GlynnDimension.dimH_GlynnSet_le_Filled32
#print axioms GlynnDimension.dimH_GlynnSet_le_Julia
#print axioms GlynnDimension.GlynnSet_completely_invariant
#print axioms GlynnDimension.glynnMap_rotate
#print axioms GlynnDimension.GlynnSet_rotate
#print axioms GlynnDimension.GlynnSet_zero_eq_closedBall
#print axioms GlynnDimension.cMmult_im_ne_zero
#print axioms GlynnDimension.cMfixed_im_ne_zero
#print axioms GlynnDimension.cMfixed_mem_slitPlane
#print axioms GlynnDimension.cpow_half_im_ne_zero
#print axioms GlynnDimension.cMmult_deriv_im_ne_zero
#print axioms GlynnDimension.cM_no_real_tangent
#print axioms GlynnDimension.omega_im_ne_zero
#print axioms GlynnDimension.omega_sq_add
#print axioms GlynnDimension.omega_cube
#print axioms GlynnDimension.omega_no_real_tangent
#print axioms GlynnDimension.branch32_rotate
#print axioms GlynnDimension.norm_omega
#print axioms GlynnDimension.omega_Filled32
#print axioms GlynnDimension.glynnMap_iterate_rotate
#print axioms GlynnDimension.Filled32_subset_Filled64
#print axioms GlynnDimension.Filled32_completely_invariant
#print axioms GlynnDimension.norm_cM_eq_three
#print axioms GlynnDimension.norm_sub_cM_le_seven
#print axioms GlynnDimension.seven_rpow_third_lt_two
#print axioms GlynnDimension.two_div_seven_rpow_third_gt_one
#print axioms GlynnDimension.no_parametrized_arc_of_omega_invariant
#print axioms GlynnDimension.no_parametrized_arc_Filled32
#print axioms GlynnDimension.zero_mem_PreimageZero
#print axioms GlynnDimension.PreimageZero_backward_invariant
#print axioms GlynnDimension.PreimageZero_subset_Filled32
#print axioms GlynnDimension.poincareLowerBase_one
#print axioms GlynnDimension.one_lt_poincareLowerBase_one
#print axioms GlynnDimension.continuous_poincareLowerBase
#print axioms GlynnDimension.exists_abscissa_gt_one
#print axioms GlynnDimension.weight_rpow
#print axioms GlynnDimension.poincare_step_ge_base
#print axioms GlynnDimension.poincare_tree_sum_ge_pow
#print axioms GlynnDimension.poincare_tree_sum_diverges
#print axioms GlynnDimension.zero_model_pressure_eq_zero
#print axioms GlynnDimension.zero_model_simon_formula
#print axioms GlynnDimension.two_lt_zeroModelExponent
#print axioms GlynnDimension.address_ifs_cover_iff
#print axioms GlynnDimension.address_ifs_32_union
#print axioms GlynnDimension.address_ifs_32_inter
#print axioms GlynnDimension.branch32_target_reflect
#print axioms GlynnDimension.mem_TargetSet_reflect
#print axioms GlynnDimension.target_sq_eq_iff
#print axioms GlynnDimension.target_self_inter_eq
