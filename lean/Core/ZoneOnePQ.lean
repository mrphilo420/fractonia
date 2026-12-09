import Mathlib
import Core.GlynnDisks

/-!
# Zone 1 core, real-ray cutoff, and general `(p, q)` escape

For `p > q ≥ 1`, we define the logarithmic `(p, q)` branch `gLogPq`, the
parameter capture loci (`Mpq`, `MpqPrin`, `MpqLog`), and the three radial
thresholds `rStar`, `cSn`, `cMax`.

This module proves:
* `zone1_disk_subset_all` and `dimH_Kpq_eq_two`: for `‖c‖ ≤ c_sn(p, q)`, the
  closed disk `D̄(0, r_*)` is forward invariant under every branch, forcing
  `dim_H K_{p,q,c} = 2`;
* `MpqPrin_pos_real_iff` and `MpqLog_pos_real_iff`: along `[0, ∞)`, both
  single-branch capture loci equal `[0, c_sn(p, q)]`;
* `not_mem_Kpq_of_super_escape`, `exists_escape_radius_pq`, and
  `isCompact_Kpq`: escape outside `R_esc(‖c‖)` and compactness of `K_{p,q,c}`.

No `sorry`; the audit is at the bottom.
-/

set_option autoImplicit false

namespace ZoneOnePQ

open Complex

/-- The logarithmic `(p, q)` branch `z ↦ c + z^(p/q)`. -/
noncomputable def gLogPq (p q : ℕ) (c z : ℂ) : ℂ :=
  c + z ^ ((p : ℂ) / (q : ℂ))

/-- Bounded-orbit set of the logarithmic `(p, q)` branch. -/
noncomputable def GLogPq (p q : ℕ) (c : ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k : ℕ, ‖(gLogPq p q c)^[k] z‖ ≤ R}

/-- Parameter capture locus `M_{p,q} = {c ∈ ℂ : 0 ∈ K_{p,q,c}}`. -/
def Mpq (p q : ℕ) : Set ℂ :=
  {c | (0 : ℂ) ∈ GlynnDisks.Kpq p q c}

/-- Principal-root parameter locus. -/
noncomputable def MpqPrin (p q : ℕ) : Set ℂ :=
  {c | (0 : ℂ) ∈ GlynnDisks.GPq p q c}

/-- Logarithmic-branch parameter locus. -/
noncomputable def MpqLog (p q : ℕ) : Set ℂ :=
  {c | (0 : ℂ) ∈ GLogPq p q c}

/-- Zone 1 invariant disk radius `r_* = (q/p)^{q/(p-q)}`. -/
noncomputable def rStar (p q : ℕ) : ℝ :=
  ((q : ℝ) / p) ^ ((q : ℝ) / ((p : ℝ) - q))

/-- Zone 1 saddle-node parameter threshold `c_sn(p, q) = ((p-q)/p) r_*`. -/
noncomputable def cSn (p q : ℕ) : ℝ :=
  (((p : ℝ) - q) / p) * rStar p q

/-- Zone 2 capture horizon `C_max(p, q) = 2^{q/(p-q)}`. -/
noncomputable def cMax (p q : ℕ) : ℝ :=
  (2 : ℝ) ^ ((q : ℝ) / ((p : ℝ) - q))

/-- The logarithmic branch satisfies `(gLogPq p q c z - c)^q = z^p`. -/
theorem gLogPq_spec {p q : ℕ} (hq : 0 < q) (c z : ℂ) :
    (gLogPq p q c z - c) ^ q = z ^ p := by
  unfold gLogPq
  rw [add_sub_cancel_left]
  have h := Complex.cpow_nat_mul z q ((p : ℂ) / (q : ℂ))
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmul : (q : ℂ) * ((p : ℂ) / (q : ℂ)) = (p : ℂ) := by field_simp [hq0]
  rw [hmul, Complex.cpow_natCast] at h
  exact h.symm

/-- `GPq p q c ⊆ Kpq p q c`. -/
theorem GPq_subset_Kpq {p q : ℕ} (hq : 0 < q) (c : ℂ) :
    GlynnDisks.GPq p q c ⊆ GlynnDisks.Kpq p q c := by
  rintro z ⟨R, hR⟩
  refine ⟨fun k ↦ (GlynnDisks.glynnMapPq p q c)^[k] z, rfl, ?_, R, hR⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply']
  exact GlynnDisks.glynnMapPq_spec p q hq c _

/-- `GLogPq p q c ⊆ Kpq p q c`. -/
theorem GLogPq_subset_Kpq {p q : ℕ} (hq : 0 < q) (c : ℂ) :
    GLogPq p q c ⊆ GlynnDisks.Kpq p q c := by
  rintro z ⟨R, hR⟩
  refine ⟨fun k ↦ (gLogPq p q c)^[k] z, rfl, ?_, R, hR⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply']
  exact gLogPq_spec hq c _

/-- `0 ∈ K_{p,q,c}` iff `c ∈ K_{p,q,c}` (since `0` maps uniquely to `c`). -/
theorem mem_Mpq_iff_self_mem_Kpq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (c : ℂ) :
    c ∈ Mpq p q ↔ c ∈ GlynnDisks.Kpq p q c := by
  constructor
  · rintro ⟨u, h0, hb, R, hR⟩
    have hu1 : u 1 = c := by
      have h := hb 0
      rw [h0, zero_pow hp.ne'] at h
      exact sub_eq_zero.mp ((pow_eq_zero_iff hq.ne').mp h)
    refine ⟨fun k ↦ u (k + 1), hu1, fun k ↦ ?_, R, fun k ↦ hR (k + 1)⟩
    simpa [Nat.add_assoc] using hb (k + 1)
  · rintro ⟨u, h0, hb, R, hR⟩
    refine ⟨fun k ↦ match k with | 0 => 0 | k + 1 => u k, rfl, ?_, max 0 R, ?_⟩
    · intro k
      cases k with
      | zero => simp [h0, zero_pow hp.ne', zero_pow hq.ne']
      | succ k => exact hb k
    · intro k
      cases k with
      | zero => simp
      | succ k => exact le_trans (hR k) (le_max_right _ _)

/-- Closed form `critRadius (p/q) = rStar p q`. -/
theorem critRadius_eq_rStar {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    GlynnDisks.critRadius ((p : ℝ) / q) = rStar p q := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hsub : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr hpq'.ne'
  unfold GlynnDisks.critRadius rStar
  have hexp : -(1 / ((p : ℝ) / q - 1)) = -((q : ℝ) / ((p : ℝ) - q)) := by
    field_simp [hq'.ne', hsub]
  rw [hexp, Real.rpow_neg (div_nonneg hp.le hq'.le),
    ← Real.inv_rpow (div_nonneg hp.le hq'.le), inv_div]

/-- Closed form `critParam (p/q) = cSn p q`. -/
theorem critParam_eq_cSn {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    GlynnDisks.critParam ((p : ℝ) / q) = cSn p q := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hP1 : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hq').2 hpq'
  have hrpos : 0 < GlynnDisks.critRadius ((p : ℝ) / q) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hrpow : (GlynnDisks.critRadius ((p : ℝ) / q)) ^ ((p : ℝ) / q - 1) =
      ((p : ℝ) / q)⁻¹ := by
    simpa [GlynnDisks.critRadius] using
      GlynnDisks.critRadius_rpow_sub ((p : ℝ) / q) (by positivity) hP1.ne'
  have hstep : (GlynnDisks.critRadius ((p : ℝ) / q)) ^ ((p : ℝ) / q) =
      ((q : ℝ) / p) * GlynnDisks.critRadius ((p : ℝ) / q) := by
    calc (GlynnDisks.critRadius ((p : ℝ) / q)) ^ ((p : ℝ) / q)
        = (GlynnDisks.critRadius ((p : ℝ) / q)) ^ (((p : ℝ) / q - 1) + 1) := by ring_nf
      _ = (GlynnDisks.critRadius ((p : ℝ) / q)) ^ ((p : ℝ) / q - 1) *
            GlynnDisks.critRadius ((p : ℝ) / q) := by
          rw [Real.rpow_add hrpos, Real.rpow_one]
      _ = ((q : ℝ) / p) * GlynnDisks.critRadius ((p : ℝ) / q) := by rw [hrpow, inv_div]
  unfold GlynnDisks.critParam cSn
  rw [hstep, critRadius_eq_rStar hq hpq]
  field_simp [hp.ne']

/-- Zone 1: `D̄(0, r_*)` is invariant under every branch when `‖c‖ ≤ c_sn(p, q)`. -/
theorem zone1_disk_subset_all {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c : ℂ} (hc : ‖c‖ ≤ cSn p q) :
    Metric.closedBall (0 : ℂ) (rStar p q) ⊆
      GlynnDisks.GPq p q c ∩ GLogPq p q c ∩ GlynnDisks.Kpq p q c := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrpos : 0 < rStar p q := Real.rpow_pos_of_pos (div_pos hq' hp) _
  have hcrit : ‖c‖ + (rStar p q) ^ ((p : ℝ) / q) ≤ rStar p q := by
    have hc' : ‖c‖ ≤ GlynnDisks.critParam ((p : ℝ) / q) := by
      rwa [critParam_eq_cSn hq hpq]
    have hcp : GlynnDisks.critParam ((p : ℝ) / q) =
        rStar p q - (rStar p q) ^ ((p : ℝ) / q) := by
      unfold GlynnDisks.critParam
      rw [critRadius_eq_rStar hq hpq]
    linarith
  have hGLog : Metric.closedBall (0 : ℂ) (rStar p q) ⊆ GLogPq p q c := by
    intro z hz
    have hz' : ‖z‖ ≤ rStar p q := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    refine ⟨rStar p q, fun k ↦ ?_⟩
    induction k with
    | zero => simpa using hz'
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact GlynnDisks.branch_maps_disk_pq p q hq c (rStar p q) hrpos.le hcrit ih
          (gLogPq_spec hq c _)
  intro z hz
  exact ⟨⟨GlynnDisks.disk_subset_branch_GPq p q hq c (rStar p q) hrpos.le hcrit hz,
    hGLog hz⟩, GlynnDisks.disk_subset_Kpq p q hq c (rStar p q) hrpos.le hcrit hz⟩

/-- Zone 1: `dim_H K_{p,q,c} = 2` for `‖c‖ ≤ c_sn(p, q)`. -/
theorem dimH_Kpq_eq_two {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c : ℂ} (hc : ‖c‖ ≤ cSn p q) :
    dimH (GlynnDisks.Kpq p q c) = 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrpos : 0 < rStar p q := Real.rpow_pos_of_pos (div_pos hq' hp) _
  have hball : Metric.ball (0 : ℂ) (rStar p q) ⊆ GlynnDisks.Kpq p q c := fun z hz ↦
    (zone1_disk_subset_all hq hpq hc (Metric.ball_subset_closedBall hz)).2
  have hne : (interior (GlynnDisks.Kpq p q c)).Nonempty :=
    ⟨0, mem_interior.2 ⟨Metric.ball 0 (rStar p q), hball, Metric.isOpen_ball, by simpa using hrpos⟩⟩
  simpa [Complex.finrank_real_complex] using Real.dimH_of_nonempty_interior hne

/-- On `[0, ∞)`, the principal-root map equals `x ↦ c + x^{p/q}`. -/
theorem glynnMapPq_ofReal_nonneg {p q : ℕ} (hq : 0 < q) (c x : ℝ) (hx : 0 ≤ x) :
    GlynnDisks.glynnMapPq p q (c : ℂ) (x : ℂ) = ((c + x ^ ((p : ℝ) / q) : ℝ) : ℂ) := by
  unfold GlynnDisks.glynnMapPq
  push_cast
  congr 1
  have hcast : ((1 : ℂ) / (q : ℂ)) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [← Complex.ofReal_pow, hcast, ← Complex.ofReal_cpow (pow_nonneg hx p)]
  congr 1
  rw [← Real.rpow_natCast x p, ← Real.rpow_mul hx]
  congr 1
  field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne']

/-- On `[0, ∞)`, the log-branch map equals `x ↦ c + x^{p/q}`. -/
theorem gLogPq_ofReal_nonneg {p q : ℕ} (_hq : 0 < q) (c x : ℝ) (hx : 0 ≤ x) :
    gLogPq p q (c : ℂ) (x : ℂ) = ((c + x ^ ((p : ℝ) / q) : ℝ) : ℂ) := by
  unfold gLogPq
  push_cast
  congr 1
  have hcast : ((p : ℂ) / (q : ℂ)) = (((p : ℝ) / q : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_cpow hx]

/-- Any real-preserving map agreeing with `c + x^{p/q}` on `[0, ∞)` escapes from `0`
when `c > c_sn(p, q)`. -/
private lemma real_branch_escape_of_gt_cSn {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c : ℝ} (hc : cSn p q < c) (f : ℂ → ℂ)
    (hf : ∀ x : ℝ, 0 ≤ x → f (x : ℂ) = ((c + x ^ ((p : ℝ) / q) : ℝ) : ℂ)) :
    ¬ ∃ R : ℝ, ∀ k : ℕ, ‖f^[k] 0‖ ≤ R := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hP1 : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hq').2 hpq'
  have hcSn_pos : 0 < cSn p q := by
    unfold cSn rStar
    exact mul_pos (div_pos (sub_pos.mpr hpq') hp) (Real.rpow_pos_of_pos (div_pos hq' hp) _)
  have hc0 : 0 ≤ c := (lt_trans hcSn_pos hc).le
  let δ : ℝ := c - cSn p q
  have hδ : 0 < δ := sub_pos.mpr hc
  have horbit : ∀ k : ℕ, ∃ x : ℝ, 0 ≤ x ∧ (k : ℝ) * δ ≤ x ∧ f^[k] 0 = (x : ℂ) := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by simp, rfl⟩
    | succ k ih =>
        rcases ih with ⟨x, hx0, hxk, hxeq⟩
        have hmax : x - x ^ ((p : ℝ) / q) ≤ cSn p q := by
          rw [← critParam_eq_cSn hq hpq]
          exact GlynnDisks.critParam_max ((p : ℝ) / q) hP1 x hx0
        refine ⟨c + x ^ ((p : ℝ) / q), add_nonneg hc0 (Real.rpow_nonneg hx0 _), ?_, ?_⟩
        · push_cast; linarith
        · rw [Function.iterate_succ_apply', hxeq, hf x hx0]
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  rcases horbit k with ⟨x, hx0, hxk, hxeq⟩
  have hnorm : ‖f^[k] 0‖ = x := by rw [hxeq, Complex.norm_real, Real.norm_of_nonneg hx0]
  have hRlt : R < (k : ℝ) * δ := (div_lt_iff₀ hδ).1 hk
  linarith [hR k]

/-- Positive-real single-branch cutoff: for `c ≥ 0`, `c ∈ M^{prin}_{p,q} ↔ c ≤ c_sn(p, q)`. -/
theorem MpqPrin_pos_real_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p) {c : ℝ} (hc0 : 0 ≤ c) :
    (c : ℂ) ∈ MpqPrin p q ↔ c ≤ cSn p q := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · intro hmem
    by_contra hlt
    exact real_branch_escape_of_gt_cSn hq hpq (lt_of_not_ge hlt)
      (GlynnDisks.glynnMapPq p q (c : ℂ)) (glynnMapPq_ofReal_nonneg hq c) hmem
  · intro hc
    have hnorm : ‖(c : ℂ)‖ ≤ cSn p q := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hc0] using hc
    have hrpos : 0 < rStar p q := Real.rpow_pos_of_pos (div_pos hq' hp) _
    have hr0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (rStar p q) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hrpos.le
    exact (zone1_disk_subset_all hq hpq hnorm hr0).1.1

/-- Positive-real single-branch cutoff for the log branch: `c ∈ M^{log}_{p,q} ↔ c ≤ c_sn`. -/
theorem MpqLog_pos_real_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p) {c : ℝ} (hc0 : 0 ≤ c) :
    (c : ℂ) ∈ MpqLog p q ↔ c ≤ cSn p q := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · intro hmem
    by_contra hlt
    exact real_branch_escape_of_gt_cSn hq hpq (lt_of_not_ge hlt)
      (gLogPq p q (c : ℂ)) (gLogPq_ofReal_nonneg hq c) hmem
  · intro hc
    have hnorm : ‖(c : ℂ)‖ ≤ cSn p q := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hc0] using hc
    have hrpos : 0 < rStar p q := Real.rpow_pos_of_pos (div_pos hq' hp) _
    have hr0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (rStar p q) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hrpos.le
    exact (zone1_disk_subset_all hq hpq hnorm hr0).1.2

/-- On `[r_*, ∞)`, `r ↦ r^{p/q} - r` is strictly increasing. -/
theorem strictMonoOn_escape_fn {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    StrictMonoOn (fun r : ℝ ↦ r ^ ((p : ℝ) / q) - r) (Set.Ici (rStar p q)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hP1 : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hq').2 hpq'
  have hrpos : 0 < rStar p q := Real.rpow_pos_of_pos (div_pos hq' hp) _
  have hrpow : (rStar p q) ^ ((p : ℝ) / q - 1) = ((p : ℝ) / q)⁻¹ := by
    rw [← critRadius_eq_rStar hq hpq]
    simpa [GlynnDisks.critRadius] using
      GlynnDisks.critRadius_rpow_sub ((p : ℝ) / q) (by positivity) hP1.ne'
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact ((Real.continuous_rpow_const (by positivity)).sub continuous_id).continuousOn
  · intro r hr
    rw [interior_Ici] at hr
    have hderiv : deriv (fun x : ℝ ↦ x ^ ((p : ℝ) / q) - x) r =
        ((p : ℝ) / q) * r ^ ((p : ℝ) / q - 1) - 1 := by
      exact ((Real.hasDerivAt_rpow_const (Or.inr hP1.le)).sub (hasDerivAt_id r)).deriv
    have hpow : (rStar p q) ^ ((p : ℝ) / q - 1) < r ^ ((p : ℝ) / q - 1) :=
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < (p : ℝ) / q - 1))
        (Set.mem_Ici.mpr hrpos.le) (Set.mem_Ici.mpr (le_trans hrpos.le hr.le)) hr
    rw [hrpow] at hpow
    have hlt : 1 < ((p : ℝ) / q) * r ^ ((p : ℝ) / q - 1) := by
      calc (1 : ℝ) = ((p : ℝ) / q) * ((p : ℝ) / q)⁻¹ := by field_simp
        _ < ((p : ℝ) / q) * r ^ ((p : ℝ) / q - 1) := mul_lt_mul_of_pos_left hpow (by positivity)
    linarith

/-- Any point with `‖z‖ > r_*` and `‖z‖^{p/q} - ‖z‖ - ‖c‖ > 0` escapes `K_{p,q,c}`. -/
theorem not_mem_Kpq_of_super_escape {p q : ℕ} (hq : 0 < q) (hpq : q < p) (c z : ℂ)
    (hr : rStar p q < ‖z‖) (hesc : 0 < ‖z‖ ^ ((p : ℝ) / q) - ‖z‖ - ‖c‖) :
    z ∉ GlynnDisks.Kpq p q c := by
  rintro ⟨u, h0, hb, R, hR⟩
  let a : ℝ := ‖z‖
  let d : ℝ := a ^ ((p : ℝ) / q) - a - ‖c‖
  have hmono := strictMonoOn_escape_fn hq hpq
  have hgrowth : ∀ k : ℕ, a + (k : ℝ) * d ≤ ‖u k‖ := by
    intro k
    induction k with
    | zero => simp [a, h0]
    | succ k ih =>
        have hkd : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
        have hak : a ≤ ‖u k‖ := by linarith
        have hle : a ^ ((p : ℝ) / q) - a ≤ ‖u k‖ ^ ((p : ℝ) / q) - ‖u k‖ :=
          hmono.monotoneOn (Set.mem_Ici.mpr hr.le)
            (Set.mem_Ici.mpr (le_trans hr.le hak)) hak
        have hsub := GlynnDisks.branch_norm_sub_pq p q hq c (u k) (u (k + 1)) (hb k)
        have htri : ‖u (k + 1) - c‖ ≤ ‖u (k + 1)‖ + ‖c‖ := by
          simpa [sub_eq_add_neg] using norm_add_le (u (k + 1)) (-c)
        push_cast
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - a) / d)
  have hkgt : R < a + (k : ℝ) * d := by rw [div_lt_iff₀ hesc] at hk; linarith
  linarith [hgrowth k, hR k]

/-- Existence of the escape radius `rho > r_*` solving `rho^{p/q} - rho = ‖c‖`. -/
theorem exists_escape_radius_pq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (c : ℂ) :
    ∃ rho : ℝ, rStar p q < rho ∧ rho ^ ((p : ℝ) / q) - rho = ‖c‖ := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hP1 : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hq').2 hpq'
  have hrlt1 : rStar p q < 1 := by
    unfold rStar
    exact Real.rpow_lt_one (div_pos hq' hp).le ((div_lt_one hp).2 hpq')
      (div_pos hq' (sub_pos.mpr hpq'))
  let N : ℝ := (‖c‖ + 2) ^ (1 / ((p : ℝ) / q - 1))
  have hN1 : 1 < N := Real.one_lt_rpow (by linarith [norm_nonneg c])
    (div_pos one_pos (sub_pos.mpr hP1))
  have hNP : N ^ ((p : ℝ) / q - 1) = ‖c‖ + 2 := by
    dsimp [N]
    rw [← Real.rpow_mul (by linarith [norm_nonneg c])]
    have hsub : (p : ℝ) / q - 1 ≠ 0 := sub_ne_zero.mpr hP1.ne'
    rw [one_div, inv_mul_cancel₀ hsub, Real.rpow_one]
  have hfN : ‖c‖ < N ^ ((p : ℝ) / q) - N := by
    have hsplit : N ^ ((p : ℝ) / q) = N * N ^ ((p : ℝ) / q - 1) := by
      calc N ^ ((p : ℝ) / q) = N ^ (1 + ((p : ℝ) / q - 1)) := by ring_nf
        _ = N * N ^ ((p : ℝ) / q - 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [hsplit, hNP]; nlinarith [norm_nonneg c]
  have hfa : (rStar p q) ^ ((p : ℝ) / q) - rStar p q = -cSn p q := by
    have hcp : GlynnDisks.critParam ((p : ℝ) / q) =
        rStar p q - (rStar p q) ^ ((p : ℝ) / q) := by
      unfold GlynnDisks.critParam; rw [critRadius_eq_rStar hq hpq]
    rw [critParam_eq_cSn hq hpq] at hcp; linarith
  have hcSn_pos : 0 < cSn p q := by
    unfold cSn rStar
    exact mul_pos (div_pos (sub_pos.mpr hpq') hp) (Real.rpow_pos_of_pos (div_pos hq' hp) _)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ ((p : ℝ) / q) - x) (Set.Icc (rStar p q) N) :=
    ((Real.continuous_rpow_const (by positivity)).sub continuous_id).continuousOn
  have hmem : ‖c‖ ∈ Set.Icc ((rStar p q) ^ ((p : ℝ) / q) - rStar p q)
      (N ^ ((p : ℝ) / q) - N) := ⟨by rw [hfa]; linarith [norm_nonneg c], hfN.le⟩
  obtain ⟨rho, hrhoI, hrho⟩ := intermediate_value_Icc (le_trans hrlt1.le hN1.le) hcont hmem
  refine ⟨rho, ?_, hrho⟩
  rcases lt_or_eq_of_le hrhoI.1 with hlt | heq
  · exact hlt
  · exfalso; dsimp only at hrho; rw [← heq, hfa] at hrho; linarith [norm_nonneg c]

/-- Every point of `K_{p,q,c}` is bounded by any escape radius `rho`. -/
theorem norm_le_of_mem_Kpq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (c z : ℂ)
    {rho : ℝ} (hrho : rStar p q < rho) (hroot : rho ^ ((p : ℝ) / q) - rho = ‖c‖)
    (hz : z ∈ GlynnDisks.Kpq p q c) :
    ‖z‖ ≤ rho := by
  by_contra hlt
  have hzgt : rho < ‖z‖ := lt_of_not_ge hlt
  have hesc : 0 < ‖z‖ ^ ((p : ℝ) / q) - ‖z‖ - ‖c‖ := by
    have hlt' := strictMonoOn_escape_fn hq hpq (Set.mem_Ici.mpr hrho.le)
      (Set.mem_Ici.mpr (le_trans hrho.le hzgt.le)) hzgt
    linarith
  exact not_mem_Kpq_of_super_escape hq hpq c z (lt_trans hrho hzgt) hesc hz

/-- `K_{p,q,c}` is compact for every `p > q ≥ 1`. -/
theorem isCompact_Kpq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (c : ℂ) :
    IsCompact (GlynnDisks.Kpq p q c) := by
  obtain ⟨rho, hrho, hroot⟩ := exists_escape_radius_pq hq hpq c
  let S : Set (ℕ → ℂ) :=
    {u | (∀ k, (u (k + 1) - c) ^ q = (u k) ^ p) ∧ ∀ k, ‖u k‖ ≤ rho}
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {u : ℕ → ℂ | ∀ k, (u (k + 1) - c) ^ q = (u k) ^ p} := by
      rw [show {u : ℕ → ℂ | ∀ k, (u (k + 1) - c) ^ q = (u k) ^ p} =
          ⋂ k, (fun u : ℕ → ℂ ↦ (u (k + 1) - c) ^ q - (u k) ^ p) ⁻¹' {0} by
        ext u; simp [sub_eq_zero]]
      exact isClosed_iInter fun k ↦ isClosed_singleton.preimage (by fun_prop)
    have h2 : IsClosed {u : ℕ → ℂ | ∀ k, ‖u k‖ ≤ rho} := by
      rw [show {u : ℕ → ℂ | ∀ k, ‖u k‖ ≤ rho} = ⋂ k, {u : ℕ → ℂ | ‖u k‖ ≤ rho} by ext u; simp]
      exact isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hScompact : IsCompact S := by
    have hpi : IsCompact (Set.univ.pi (fun _ : ℕ ↦ Metric.closedBall (0 : ℂ) rho)) :=
      isCompact_univ_pi (fun _ ↦ isCompact_closedBall (0 : ℂ) rho)
    refine IsCompact.of_isClosed_subset hpi hSclosed fun u hu ↦ ?_
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_implies]
    exact hu.2
  have himage : (fun u : ℕ → ℂ ↦ u 0) '' S = GlynnDisks.Kpq p q c := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, rfl, hu.1, ⟨rho, hu.2⟩⟩
    · rintro ⟨u, h0, hb, R, hR⟩
      have hbdd : ∀ k, ‖u k‖ ≤ rho := fun k ↦
        norm_le_of_mem_Kpq hq hpq c (u k) hrho hroot
          ⟨fun j ↦ u (k + j), rfl, fun j ↦ by simpa [Nat.add_assoc] using hb (k + j),
            R, fun j ↦ hR (k + j)⟩
      exact ⟨u, ⟨hb, hbdd⟩, h0⟩
  rw [← himage]
  exact hScompact.image (continuous_apply 0)

#print axioms ZoneOnePQ.gLogPq_spec
#print axioms ZoneOnePQ.GPq_subset_Kpq
#print axioms ZoneOnePQ.GLogPq_subset_Kpq
#print axioms ZoneOnePQ.mem_Mpq_iff_self_mem_Kpq
#print axioms ZoneOnePQ.critRadius_eq_rStar
#print axioms ZoneOnePQ.critParam_eq_cSn
#print axioms ZoneOnePQ.zone1_disk_subset_all
#print axioms ZoneOnePQ.dimH_Kpq_eq_two
#print axioms ZoneOnePQ.MpqPrin_pos_real_iff
#print axioms ZoneOnePQ.MpqLog_pos_real_iff
#print axioms ZoneOnePQ.strictMonoOn_escape_fn
#print axioms ZoneOnePQ.not_mem_Kpq_of_super_escape
#print axioms ZoneOnePQ.exists_escape_radius_pq
#print axioms ZoneOnePQ.norm_le_of_mem_Kpq
#print axioms ZoneOnePQ.isCompact_Kpq

end ZoneOnePQ
