import Mathlib
import Core.ZoneOnePQ
import Dimension.GlynnDimension

/-!
# Capture horizon, parity dichotomy, and continuum trichotomy for `(p, q)`

Building on `ZoneOnePQ`, this module proves:
* `Mpq_norm_le_cMax`: every parameter `c ∈ M_{p,q}` satisfies `‖c‖ ≤ 2^{q/(p-q)}`;
* `horizon_empty_of_odd_p`: for odd `p`, `M_{p,q} ∩ ∂B(0, C_max) = ∅`;
* `horizon_iff_of_even_p`, `even_horizon_sibling_escape`, and
  `even_horizon_multiplier`: for even `p`, the horizon is the exact
  Misiurewicz family `c^{p-q} = (-2)^q` with multiplier `+2p/q` and all `q - 1`
  siblings escaping;
* `real_horizon_branch_split` and `flagship_four_three_neg_eight`: universal
  real-resonant branch split (`c_* ∈ M^{prin} \ M^{log}`) and `(4, 3)` at `-8`;
* `rosette_two_cycle_mem_Mpq` and `even_q_strict_trichotomy`: the unit-circle
  2-cycle rosette `c^{p-q} = (-1)^q` and the even-`q` interval `(c_sn, 1]`
  with `0 ∈ K_{p,q,c} \ (K^{prin} ∪ K^{log})` and `dim_H K_{p,q,c} ≥ 1`.

No `sorry`; the audit is at the bottom.
-/

set_option autoImplicit false

namespace HorizonParity

open Complex ZoneOnePQ

/-- `r_* < 1` for every `0 < q < p`. -/
private lemma rStar_lt_one {p q : ℕ} (hq : 0 < q) (hpq : q < p) : rStar p q < 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  unfold rStar
  exact Real.rpow_lt_one (div_pos hq' hp).le ((div_lt_one hp).2 hpq')
    (div_pos hq' (sub_pos.mpr hpq'))

/-- `1 < C_max(p, q)` for every `0 < q < p`. -/
lemma cMax_gt_one {p q : ℕ} (hq : 0 < q) (hpq : q < p) : 1 < cMax p q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  unfold cMax
  exact Real.one_lt_rpow (by norm_num) (div_pos hq' (sub_pos.mpr hpq'))

/-- `c_sn(p, q) < 1` for every `0 < q < p`. -/
theorem cSn_lt_one {p q : ℕ} (hq : 0 < q) (hpq : q < p) : cSn p q < 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hrlt1 : rStar p q < 1 := rStar_lt_one hq hpq
  have hfrac : ((p : ℝ) - q) / p < 1 := by rw [div_lt_one hp]; linarith
  unfold cSn
  nlinarith [div_pos (sub_pos.mpr hpq') hp]

/-- `(C_max(p, q))^{(p - q)/q} = 2`. -/
private lemma cMax_rpow_sub {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    (cMax p q) ^ (((p : ℝ) - q) / q) = 2 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsub : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.ne')
  unfold cMax
  rw [← Real.rpow_mul (by norm_num)]
  field_simp [hq', hsub]
  simp

/-- `(C_max(p, q))^{p/q} = 2 * C_max(p, q)`. -/
private lemma cMax_rpow_pq {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    (cMax p q) ^ ((p : ℝ) / q) = 2 * cMax p q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpos : 0 < cMax p q := lt_trans zero_lt_one (cMax_gt_one hq hpq)
  calc (cMax p q) ^ ((p : ℝ) / q)
      = (cMax p q) ^ (1 + (((p : ℝ) - q) / q)) := by congr 1; field_simp [hq']; ring
    _ = (cMax p q) ^ (1 : ℝ) * (cMax p q) ^ (((p : ℝ) - q) / q) := Real.rpow_add hpos _ _
    _ = cMax p q * 2 := by rw [Real.rpow_one, cMax_rpow_sub hq hpq]
    _ = 2 * cMax p q := by ring

/-- `(C_max(p, q))^{p - q} = 2^q`. -/
private lemma cMax_pow_sub {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    (cMax p q) ^ (p - q) = (2 : ℝ) ^ q := by
  have hsub : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.ne')
  unfold cMax
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((q : ℝ) / ((p : ℝ) - q))), ← Real.rpow_mul (by norm_num)]
  rw [Nat.cast_sub hpq.le]
  field_simp [hsub]
  rw [Real.rpow_natCast]

/-- Parallelogram norm rigidity: `‖w‖ ≤ ‖c‖` and `‖w - c‖ = 2 * ‖c‖` force `w = -c`. -/
lemma parallelogram_rigidity {w c : ℂ} (hw : ‖w‖ ≤ ‖c‖) (hsub : ‖w - c‖ = 2 * ‖c‖) :
    w = -c := by
  have hpar : ‖w + c‖ ^ 2 + ‖w - c‖ ^ 2 = 2 * (‖w‖ ^ 2 + ‖c‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hsq_le : ‖w + c‖ ^ 2 ≤ 0 := by
    have hw2 : ‖w‖ ^ 2 ≤ ‖c‖ ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg c]
    rw [hsub] at hpar
    linarith
  exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w + c)]))

/-- Zone 2 capture horizon: `c ∈ M_{p,q} → ‖c‖ ≤ C_max(p, q)`. -/
theorem Mpq_norm_le_cMax {p q : ℕ} (hq : 0 < q) (hpq : q < p) {c : ℂ} (hc : c ∈ Mpq p q) :
    ‖c‖ ≤ cMax p q := by
  have hp : 0 < p := lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  by_contra hlt
  have hgt : cMax p q < ‖c‖ := lt_of_not_ge hlt
  have hc1 : (1 : ℝ) < ‖c‖ := lt_trans (cMax_gt_one hq hpq) hgt
  have hpow_gt : (2 : ℝ) < ‖c‖ ^ (((p : ℝ) - q) / q) := by
    rw [← cMax_rpow_sub hq hpq]
    exact Real.rpow_lt_rpow (by linarith [cMax_gt_one hq hpq]) hgt
      (div_pos (sub_pos.mpr hpq') hq')
  have hsplit : ‖c‖ ^ ((p : ℝ) / q) = ‖c‖ * ‖c‖ ^ (((p : ℝ) - q) / q) := by
    calc ‖c‖ ^ ((p : ℝ) / q) = ‖c‖ ^ (1 + (((p : ℝ) - q) / q)) := by
          congr 1; field_simp [hq'.ne']; ring
      _ = ‖c‖ * ‖c‖ ^ (((p : ℝ) - q) / q) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hesc : 0 < ‖c‖ ^ ((p : ℝ) / q) - ‖c‖ - ‖c‖ := by rw [hsplit]; nlinarith
  exact not_mem_Kpq_of_super_escape hq hpq c c (lt_trans (rStar_lt_one hq hpq) hc1) hesc
    ((mem_Mpq_iff_self_mem_Kpq hp hq c).1 hc)

/-- On the horizon `‖c‖ = C_max(p, q)`, any bounded critical orbit is forced to be
`0 ↦ c ↦ -c ↦ -c ↦ ⋯`, with `c^{p-q} = (-2)^q` and `(-2c)^q = (-c)^p`. -/
theorem horizon_orbit_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c : ℂ} (hc : ‖c‖ = cMax p q) {u : ℕ → ℂ} (hu0 : u 0 = 0)
    (hub : ∀ k, (u (k + 1) - c) ^ q = (u k) ^ p)
    (hbdd : ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R) :
    (∀ k, ‖u k‖ ≤ ‖c‖) ∧ u 1 = c ∧ (∀ k, u (k + 2) = -c) ∧
      c ^ (p - q) = (-2 : ℂ) ^ q ∧ (-2 * c) ^ q = (-c) ^ p := by
  have hp : 0 < p := lt_trans hq hpq
  have hcpow2 : ‖c‖ ^ ((p : ℝ) / q) = 2 * ‖c‖ := by rw [hc, cMax_rpow_pq hq hpq]
  have hrlt : rStar p q < ‖c‖ := hc ▸ lt_trans (rStar_lt_one hq hpq) (cMax_gt_one hq hpq)
  have hle : ∀ k, ‖u k‖ ≤ ‖c‖ := fun k ↦ by
    rcases hbdd with ⟨R, hR⟩
    exact norm_le_of_mem_Kpq hq hpq c (u k) hrlt (by linarith)
      ⟨fun j ↦ u (k + j), rfl, fun j ↦ by simpa [Nat.add_assoc] using hub (k + j),
        R, fun j ↦ hR (k + j)⟩
  have hu1 : u 1 = c := by
    have h := hub 0
    rw [hu0, zero_pow hp.ne'] at h
    exact sub_eq_zero.mp ((pow_eq_zero_iff hq.ne').mp h)
  have hu_neg : ∀ k, u (k + 2) = -c := by
    intro k
    induction k with
    | zero =>
        have hsub : ‖u 2 - c‖ = 2 * ‖c‖ := by
          rw [GlynnDisks.branch_norm_sub_pq p q hq c (u 1) (u 2) (hub 1), hu1, hcpow2]
        exact parallelogram_rigidity (hle 2) hsub
    | succ k ih =>
        have hsub : ‖u (k + 3) - c‖ = 2 * ‖c‖ := by
          rw [GlynnDisks.branch_norm_sub_pq p q hq c (u (k + 2)) (u (k + 3)) (hub (k + 2)),
            ih, norm_neg, hcpow2]
        exact parallelogram_rigidity (hle (k + 3)) hsub
  have hc0 : c ≠ 0 := by intro h0; rw [h0] at hrlt; linarith [rStar_lt_one hq hpq, norm_nonneg c]
  have hstep1 : (-2 * c) ^ q = c ^ p := by
    simpa [hu1, hu_neg 0, show (-c - c) = -2 * c by ring] using hub 1
  have hstep2 : (-2 * c) ^ q = (-c) ^ p := by
    simpa [hu_neg 0, hu_neg 1, show (-c - c) = -2 * c by ring] using hub 2
  have hpoly : c ^ (p - q) = (-2 : ℂ) ^ q := by
    have hmul : c ^ (p - q) * c ^ q = (-2 : ℂ) ^ q * c ^ q := by
      rw [← pow_add, Nat.sub_add_cancel hpq.le, ← mul_pow, hstep1]
    exact mul_right_cancel₀ (pow_ne_zero q hc0) hmul
  exact ⟨hle, hu1, hu_neg, hpoly, hstep2⟩

/-- Horizon parity dichotomy (odd `p`): `M_{p,q} ∩ ∂B(0, C_max) = ∅`. -/
theorem horizon_empty_of_odd_p {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hp : Odd p)
    {c : ℂ} (hc : c ∈ Mpq p q) :
    ‖c‖ < cMax p q := by
  refine lt_of_le_of_ne (Mpq_norm_le_cMax hq hpq hc) fun heq ↦ ?_
  rcases hc with ⟨u, hu0, hub, hbdd⟩
  obtain ⟨_, hu1, hu_neg, _, h2⟩ := horizon_orbit_eq hq hpq heq hu0 hub hbdd
  have h1 : (-2 * c) ^ q = c ^ p := by
    simpa [hu1, hu_neg 0, show (-c - c) = -2 * c by ring] using hub 1
  have hcp0 : c ^ p = 0 := by
    have h : c ^ p = -(c ^ p) := by rw [← h1, h2, hp.neg_pow]
    have h2cp : 2 * c ^ p = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2cp).resolve_left (by norm_num)
  have hc0 : c = 0 := (pow_eq_zero_iff (lt_trans hq hpq).ne').mp hcp0
  have hcm := cMax_gt_one hq hpq
  rw [hc0, norm_zero] at heq
  linarith

/-- Horizon parity dichotomy (even `p`): exact Misiurewicz roots `c^{p-q} = (-2)^q`. -/
theorem horizon_iff_of_even_p {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hp : Even p) (c : ℂ) :
    (c ∈ Mpq p q ∧ ‖c‖ = cMax p q) ↔ c ^ (p - q) = (-2 : ℂ) ^ q := by
  constructor
  · rintro ⟨⟨u, hu0, hub, hbdd⟩, heq⟩
    exact (horizon_orbit_eq hq hpq heq hu0 hub hbdd).2.2.2.1
  · intro hpoly
    have hsub_pos : 0 < p - q := Nat.sub_pos_of_lt hpq
    have hc_norm : ‖c‖ = cMax p q := by
      have hn : ‖c‖ ^ (p - q) = (2 : ℝ) ^ q := by
        calc ‖c‖ ^ (p - q) = ‖c ^ (p - q)‖ := (norm_pow c (p - q)).symm
          _ = ‖(-2 : ℂ) ^ q‖ := by rw [hpoly]
          _ = (2 : ℝ) ^ q := by simp
      apply (pow_left_inj₀ (norm_nonneg c) (by positivity) hsub_pos.ne').1
      rw [hn, cMax_pow_sub hq hpq]
    have hstep1 : (-2 * c) ^ q = c ^ p := by
      calc (-2 * c) ^ q = (-2 : ℂ) ^ q * c ^ q := mul_pow _ _ _
        _ = c ^ (p - q) * c ^ q := by rw [hpoly]
        _ = c ^ p := by rw [← pow_add, Nat.sub_add_cancel hpq.le]
    have hstep2 : (-2 * c) ^ q = (-c) ^ p := by rw [hstep1, hp.neg_pow]
    refine ⟨⟨fun k ↦ match k with | 0 => 0 | 1 => c | _ + 2 => -c, rfl, ?_, ‖c‖, ?_⟩, hc_norm⟩
    · intro k
      cases k with
      | zero => simp [zero_pow (lt_trans hq hpq).ne', zero_pow hq.ne']
      | succ k => cases k with
          | zero => simpa [show (-c - c) = -2 * c by ring] using hstep1
          | succ k => simpa [show (-c - c) = -2 * c by ring] using hstep2
    · intro k
      cases k with
      | zero => simp
      | succ k => cases k with | zero => simp | succ k => simp

/-- Every nontrivial sibling `w = c(1 - 2ζ)` (`ζ^q = 1`, `ζ ≠ 1`) on the even-`p`
horizon strictly escapes `K_{p,q,c}`. -/
theorem even_horizon_sibling_escape {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c ζ : ℂ} (hc : ‖c‖ = cMax p q) (hζ : ζ ^ q = 1) (hζne : ζ ≠ 1) :
    ‖c‖ < ‖c * (1 - 2 * ζ)‖ ∧ c * (1 - 2 * ζ) ∉ GlynnDisks.Kpq p q c := by
  have hc0 : 0 < ‖c‖ := hc ▸ lt_trans zero_lt_one (cMax_gt_one hq hpq)
  have hζn : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hq.ne').1 (by rw [← norm_pow, hζ, norm_one])
  have hζsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hζn
    simpa [Complex.sq_norm, Complex.normSq_apply] using h
  have hre_lt : ζ.re < 1 := by
    by_contra hge
    have hle : 1 ≤ ζ.re := le_of_not_gt hge
    exact hζne (Complex.ext (by nlinarith) (by nlinarith))
  have hmul_gt : 1 < ‖1 - 2 * ζ‖ := by
    have hsq : ‖1 - 2 * ζ‖ ^ 2 = 5 - 4 * ζ.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofReal, Complex.im_ofReal]
      nlinarith
    nlinarith [norm_nonneg (1 - 2 * ζ)]
  have hlt : ‖c‖ < ‖c * (1 - 2 * ζ)‖ := by rw [norm_mul]; exact lt_mul_of_one_lt_right hc0 hmul_gt
  refine ⟨hlt, ?_⟩
  have hrlt : rStar p q < ‖c‖ := hc ▸ lt_trans (rStar_lt_one hq hpq) (cMax_gt_one hq hpq)
  have hroot : ‖c‖ ^ ((p : ℝ) / q) - ‖c‖ = ‖c‖ := by rw [hc, cMax_rpow_pq hq hpq]; ring
  have hesc : 0 < ‖c * (1 - 2 * ζ)‖ ^ ((p : ℝ) / q) - ‖c * (1 - 2 * ζ)‖ - ‖c‖ := by
    have hlt' := strictMonoOn_escape_fn hq hpq (Set.mem_Ici.mpr hrlt.le)
      (Set.mem_Ici.mpr (le_trans hrlt.le hlt.le)) hlt
    linarith
  exact not_mem_Kpq_of_super_escape hq hpq c _ (lt_trans hrlt hlt) hesc

/-- Exact positive rational multiplier `+2p/q` at the even-`p` horizon fixed point `-c`. -/
theorem even_horizon_multiplier {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hp : Even p)
    {c : ℂ} (hc0 : c ≠ 0) (hc : c ^ (p - q) = (-2 : ℂ) ^ q) :
    ((p : ℂ) / q) * (-c) ^ (p - 1) / (-c - c) ^ (q - 1) = (2 * p : ℂ) / q := by
  have hp1 : 1 ≤ p := Nat.succ_le_of_lt (lt_trans hq hpq)
  have hq1 : 1 ≤ q := hq
  have hsub : (-c - c) = -2 * c := by ring
  have hpow : (-c) ^ p = (-2 * c) ^ q := by
    rw [hp.neg_pow, mul_pow, ← hc, ← pow_add, Nat.sub_add_cancel hpq.le]
  have h1 : (-c) ^ (p - 1) * (-c) = (-2 * c) ^ (q - 1) * (-2 * c) := by
    calc (-c) ^ (p - 1) * (-c) = (-c) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp1]
      _ = (-2 * c) ^ q := hpow
      _ = (-2 * c) ^ (q - 1) * (-2 * c) := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  have hden : (-2 * c) ^ (q - 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hc0)
  have hrat : (-c) ^ (p - 1) / (-2 * c) ^ (q - 1) = 2 := by
    rw [div_eq_iff hden]
    apply mul_right_cancel₀ hc0
    linear_combination -h1
  rw [hsub, mul_div_assoc, hrat]
  ring

/-- On the negative real horizon `c_* = -C_max(2m, q)`, `0 ↦ c_* ↦ -c_* ↦ -c_*` under
the principal-root map, so `{0, c_*, -c_*} ⊆ GPq`. -/
private lemma real_horizon_prin_mem {m q : ℕ} (hq : 0 < q) (hpq : q < 2 * m) :
    let cStar : ℝ := -(cMax (2 * m) q)
    ({0, (cStar : ℂ), (-cStar : ℂ)} : Set ℂ) ⊆ GlynnDisks.GPq (2 * m) q (cStar : ℂ) := by
  intro cStar
  have hcMax_pos : 0 < cMax (2 * m) q := lt_trans zero_lt_one (cMax_gt_one hq hpq)
  have hr_pos : 0 < -cStar := by simpa [cStar] using hcMax_pos
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrpow : (-cStar) ^ ((2 * m : ℝ) / q) = 2 * (-cStar) := by
    have h1 : (-cStar) = cMax (2 * m) q := by simp [cStar]
    simpa [h1] using cMax_rpow_pq (p := 2 * m) hq hpq
  have hstep : GlynnDisks.glynnMapPq (2 * m) q (cStar : ℂ) (cStar : ℂ) = (-cStar : ℂ) := by
    unfold GlynnDisks.glynnMapPq
    have hev : (cStar : ℂ) ^ (2 * m) = (((-cStar) ^ (2 * m) : ℝ) : ℂ) := by
      rw [show (cStar : ℂ) = -((-cStar : ℝ) : ℂ) by push_cast; ring,
        (⟨m, by ring⟩ : Even (2 * m)).neg_pow, Complex.ofReal_pow]
    have hcast : ((1 : ℂ) / (q : ℂ)) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hcpow : (((-cStar) ^ (2 * m) : ℝ) : ℂ) ^ ((1 : ℂ) / q) = ((2 * (-cStar) : ℝ) : ℂ) := by
      rw [hcast, ← Complex.ofReal_cpow (pow_nonneg hr_pos.le _)]
      congr 1
      rw [← Real.rpow_natCast (-cStar) (2 * m), ← Real.rpow_mul hr_pos.le]
      simpa [show ((2 * m : ℕ) : ℝ) * (1 / (q : ℝ)) = (2 * m : ℝ) / q by push_cast; ring]
        using hrpow
    rw [hev, hcpow]; push_cast; ring
  have hfix : GlynnDisks.glynnMapPq (2 * m) q (cStar : ℂ) (-cStar : ℂ) = (-cStar : ℂ) := by
    have hev : ((-cStar : ℂ)) ^ (2 * m) = (cStar : ℂ) ^ (2 * m) := by
      rw [show (-cStar : ℂ) = -(cStar : ℂ) by push_cast; ring,
        (⟨m, by ring⟩ : Even (2 * m)).neg_pow]
    unfold GlynnDisks.glynnMapPq at hstep ⊢
    rwa [hev]
  have h0 : GlynnDisks.glynnMapPq (2 * m) q (cStar : ℂ) 0 = (cStar : ℂ) := by
    unfold GlynnDisks.glynnMapPq
    rw [zero_pow (by omega), Complex.zero_cpow (by simp [hq.ne'])]; ring
  have hfix_mem : (-cStar : ℂ) ∈ GlynnDisks.GPq (2 * m) q (cStar : ℂ) := by
    refine ⟨‖(-cStar : ℂ)‖, fun k ↦ ?_⟩
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hfix]; simp
  have hc_mem : (cStar : ℂ) ∈ GlynnDisks.GPq (2 * m) q (cStar : ℂ) :=
    (GlynnDisks.GPq_completely_invariant (cStar : ℂ) (cStar : ℂ)).2 (by rw [hstep]; exact hfix_mem)
  have h0_mem : (0 : ℂ) ∈ GlynnDisks.GPq (2 * m) q (cStar : ℂ) :=
    (GlynnDisks.GPq_completely_invariant (cStar : ℂ) 0).2 (by rw [h0]; exact hc_mem)
  intro z hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- Universal real-resonant branch split (`q ≥ 3`): `c_* = -C_max(2m, q)` lies in
`M_{2m,q}` and `M^{prin}_{2m,q}`, but escapes under the logarithmic branch (`∉ M^{log}`). -/
theorem real_horizon_branch_split {m q : ℕ} (hq3 : 3 ≤ q) (hpq : q < 2 * m)
    (hcop : Nat.Coprime (2 * m) q) :
    let cStar : ℝ := -(cMax (2 * m) q)
    (cStar : ℂ) ∈ Mpq (2 * m) q ∧
      ({0, (cStar : ℂ), (-cStar : ℂ)} : Set ℂ) ⊆ GlynnDisks.GPq (2 * m) q (cStar : ℂ) ∧
      (cStar : ℂ) ∉ MpqLog (2 * m) q := by
  intro cStar
  have hq : 0 < q := by omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcMax_pos : 0 < cMax (2 * m) q := lt_trans zero_lt_one (cMax_gt_one hq hpq)
  have hr_pos : 0 < -cStar := by simpa [cStar] using hcMax_pos
  have hnorm : ‖(cStar : ℂ)‖ = cMax (2 * m) q := by
    rw [Complex.norm_real, Real.norm_of_nonpos (by linarith)]; simp [cStar]
  have hodd_q : Odd q := by
    by_contra hne
    have h2 : 2 ∣ Nat.gcd (2 * m) q :=
      Nat.dvd_gcd ⟨m, rfl⟩ (Nat.not_odd_iff_even.mp hne).two_dvd
    rw [hcop.gcd_eq_one] at h2; omega
  have hpoly : (cStar : ℂ) ^ (2 * m - q) = (-2 : ℂ) ^ q := by
    obtain ⟨k, hk⟩ := hodd_q
    have hodd_sub : Odd (2 * m - q) := ⟨m - k - 1, by omega⟩
    have hrpow : (-cStar) ^ (2 * m - q) = (2 : ℝ) ^ q := by
      rw [show (-cStar) = cMax (2 * m) q by simp [cStar]]
      exact cMax_pow_sub hq hpq
    rw [show (cStar : ℂ) = -((-cStar : ℝ) : ℂ) by push_cast; ring, hodd_sub.neg_pow,
      ← Complex.ofReal_pow, hrpow, hodd_q.neg_pow]
    push_cast; ring
  have hcMpq : (cStar : ℂ) ∈ Mpq (2 * m) q :=
    ((horizon_iff_of_even_p hq hpq ⟨m, by ring⟩ (cStar : ℂ)).2 hpoly).1
  let ζ : ℂ := Complex.exp ((2 * Real.pi * m / q : ℝ) * Complex.I)
  have hlog_c : gLogPq (2 * m) q (cStar : ℂ) (cStar : ℂ) = (cStar : ℂ) * (1 - 2 * ζ) := by
    let r : ℝ := -cStar
    have hrpow : r ^ ((2 * m : ℝ) / q) = 2 * r := by
      simpa [r, cStar] using cMax_rpow_pq (p := 2 * m) hq hpq
    have hc0 : (cStar : ℂ) ≠ 0 := by exact_mod_cast (by linarith : cStar ≠ 0)
    have hlog : Complex.log (cStar : ℂ) = (Real.log r : ℂ) + Real.pi * Complex.I := by
      rw [show (cStar : ℂ) = (-r : ℝ) by simp [r], Complex.ofReal_neg, Complex.log_neg_ofReal hr_pos]
    have hcpow : (cStar : ℂ) ^ ((2 * m : ℂ) / q) = ((2 * r : ℝ) : ℂ) * ζ := by
      rw [Complex.cpow_def_of_ne_zero hc0, hlog, add_mul, Complex.exp_add]
      have h1 : Complex.exp ((Real.log r : ℂ) * ((2 * m : ℂ) / q)) = ((2 * r : ℝ) : ℂ) := by
        rw [show (Real.log r : ℂ) * ((2 * m : ℂ) / q) =
            ((Real.log r * ((2 * m : ℝ) / q) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr_pos, hrpow]
      have h2 : Complex.exp (Real.pi * Complex.I * ((2 * m : ℂ) / q)) = ζ := by
        dsimp [ζ]; congr 1; push_cast; ring
      rw [h1, h2]
    unfold gLogPq
    rw [hcpow, show ((2 * r : ℝ) : ℂ) = -2 * (cStar : ℂ) by simp [r]]
    ring
  have hζq : ζ ^ q = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, show (q : ℂ) * ((2 * Real.pi * m / q : ℝ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hq'.ne'],
      Complex.exp_nat_mul_two_pi_mul_I]
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_add] at him
    have hdivZ : (m : ℤ) = k * q := by
      have : (m : ℝ) = (k : ℝ) * q := by
        field_simp [hq'.ne'] at him; nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hdvd : q ∣ Nat.gcd (2 * m) q :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right (Int.ofNat_dvd.mp ⟨k, by linarith⟩) 2) dvd_rfl
    rw [hcop.gcd_eq_one] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
  have hlog_not : (cStar : ℂ) ∉ MpqLog (2 * m) q := by
    rintro ⟨R, hR⟩
    have hstep0 : gLogPq (2 * m) q (cStar : ℂ) 0 = (cStar : ℂ) := by
      unfold gLogPq; rw [Complex.zero_cpow (by simp [hq.ne'])]; ring
    have hw_glog : (cStar : ℂ) * (1 - 2 * ζ) ∈ GLogPq (2 * m) q (cStar : ℂ) := by
      refine ⟨R, fun k ↦ ?_⟩
      simpa [Function.iterate_succ_apply, hstep0, hlog_c] using hR (k + 2)
    exact (even_horizon_sibling_escape hq hpq hnorm hζq hζne).2
      (GLogPq_subset_Kpq hq (cStar : ℂ) hw_glog)
  exact ⟨hcMpq, real_horizon_prin_mem hq hpq, hlog_not⟩

/-- Concrete `(4, 3)` capture horizon: `C_max(4, 3) = 8`. -/
theorem cMax_four_three : cMax 4 3 = 8 := by
  unfold cMax; norm_num

/-- Flagship `(4, 3)` at `c = -8`: `c ∈ M_{4,3}`, `{0, -8, 8} ⊆ GPq 4 3 (-8)`,
and `c ∉ M^{log}_{4,3}`. -/
theorem flagship_four_three_neg_eight :
    (-8 : ℂ) ∈ Mpq 4 3 ∧
      ({0, (-8 : ℂ), (8 : ℂ)} : Set ℂ) ⊆ GlynnDisks.GPq 4 3 (-8) ∧
      (-8 : ℂ) ∉ MpqLog 4 3 := by
  have h := real_horizon_branch_split (m := 2) (q := 3) (by norm_num) (by norm_num) (by decide)
  have hc8 : (-(cMax (2 * 2) 3) : ℝ) = -8 := by have := cMax_four_three; linarith
  simpa [hc8] using h

/-- Unit-circle critical 2-cycle rosette: `c^{p-q} = (-1)^q → c ∈ M_{p,q}`. -/
theorem rosette_two_cycle_mem_Mpq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {c : ℂ} (hc : c ^ (p - q) = (-1 : ℂ) ^ q) :
    ‖c‖ = 1 ∧ c ∈ Mpq p q := by
  have hsub : 0 < p - q := Nat.sub_pos_of_lt hpq
  have hn : ‖c‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg c) hsub.ne').1
      (by rw [← norm_pow, hc, norm_pow, norm_neg, norm_one, one_pow])
  have hret : (0 - c) ^ q = c ^ p := by
    calc (0 - c) ^ q = (-1 : ℂ) ^ q * c ^ q := by rw [zero_sub, neg_eq_neg_one_mul, mul_pow]
      _ = c ^ (p - q) * c ^ q := by rw [hc]
      _ = c ^ p := by rw [← pow_add, Nat.sub_add_cancel hpq.le]
  refine ⟨hn, ⟨fun k ↦ if Even k then 0 else c, by simp, ?_, 1, ?_⟩⟩
  · intro k
    by_cases hk : Even k
    · have hk1 : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk1, zero_pow (lt_trans hq hpq).ne', zero_pow hq.ne']
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simpa [hk, hk1] using hret
  · intro k; by_cases hk : Even k <;> simp [hk, hn]

/-- For even `q` and `c ∈ [0, 1]`, `[0, c] ⊆ K_{p,q,c}` via the real inward branch. -/
theorem even_q_interval_subset_Kpq {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hq_even : Even q) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Complex.ofReal '' Set.Icc 0 c ⊆ GlynnDisks.Kpq p q (c : ℂ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hP1 : (1 : ℝ) < (p : ℝ) / q := (one_lt_div hq').2 (by exact_mod_cast hpq)
  let g : ℝ → ℝ := fun x ↦ c - x ^ ((p : ℝ) / q)
  have hg_maps : ∀ x ∈ Set.Icc 0 c, g x ∈ Set.Icc 0 c := by
    intro x hx
    have hpow_le : x ^ ((p : ℝ) / q) ≤ x := by
      by_cases hx0 : x = 0
      · subst hx0; rw [Real.zero_rpow (by positivity)]
      · exact Real.rpow_le_self_of_le_one hx.1 (le_trans hx.2 hc1) hP1.le
    exact ⟨by dsimp [g]; linarith [hx.2], by dsimp [g]; linarith [Real.rpow_nonneg hx.1 ((p : ℝ) / q)]⟩
  have hg_spec : ∀ x : ℝ, 0 ≤ x → (((g x : ℝ) : ℂ) - (c : ℂ)) ^ q = ((x : ℝ) : ℂ) ^ p := by
    intro x hx
    rw [show ((g x : ℝ) : ℂ) - (c : ℂ) = -((x ^ ((p : ℝ) / q) : ℝ) : ℂ) by dsimp [g]; push_cast; ring,
      hq_even.neg_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
    congr 1; field_simp [hq'.ne']
  rintro _ ⟨x, hx, rfl⟩
  have hiter : ∀ k, g^[k] x ∈ Set.Icc 0 c := fun k ↦ by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg_maps _ ih
  refine ⟨fun k ↦ ((g^[k] x : ℝ) : ℂ), rfl, ?_, 1, ?_⟩
  · intro k; dsimp only; rw [Function.iterate_succ_apply']; exact hg_spec _ (hiter k).1
  · intro k; rw [Complex.norm_real, Real.norm_of_nonneg (hiter k).1]; exact le_trans (hiter k).2 hc1

/-- Even-`q` continuum trichotomy: for `c ∈ (c_sn(p, q), 1]`, `0 ∈ K_{p,q,c}` with
`dim_H K_{p,q,c} ≥ 1` while both `0 ∉ GPq` and `0 ∉ GLogPq`. -/
theorem even_q_strict_trichotomy {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hq_even : Even q) {c : ℝ} (hc_lo : cSn p q < c) (hc_hi : c ≤ 1) :
    (c : ℂ) ∈ Mpq p q ∧ (c : ℂ) ∉ MpqPrin p q ∧ (c : ℂ) ∉ MpqLog p q ∧
      (1 : ℝ≥0∞) ≤ dimH (GlynnDisks.Kpq p q (c : ℂ)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast lt_trans hq hpq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq' : (q : ℝ) < p := by exact_mod_cast hpq
  have hcSn_pos : 0 < cSn p q := by
    unfold cSn rStar
    exact mul_pos (div_pos (sub_pos.mpr hpq') hp) (Real.rpow_pos_of_pos (div_pos hq' hp) _)
  have hc0 : 0 < c := lt_trans hcSn_pos hc_lo
  have hsub := even_q_interval_subset_Kpq hq hpq hq_even hc0.le hc_hi
  have h0_mem : (c : ℂ) ∈ Mpq p q := hsub ⟨0, ⟨le_rfl, hc0.le⟩, rfl⟩
  have hprin : (c : ℂ) ∉ MpqPrin p q := by
    rw [MpqPrin_pos_real_iff hq hpq hc0.le]; exact not_le_of_gt hc_lo
  have hlog : (c : ℂ) ∉ MpqLog p q := by
    rw [MpqLog_pos_real_iff hq hpq hc0.le]; exact not_le_of_gt hc_lo
  have hdim_int : dimH (Set.Icc (0 : ℝ) c) = 1 := by
    have hne : (interior (Set.Icc (0 : ℝ) c)).Nonempty :=
      ⟨c / 2, by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩⟩
    simpa [Real.finrank_real_self] using Real.dimH_of_nonempty_interior hne
  have hdim_img : dimH (Complex.ofReal '' Set.Icc (0 : ℝ) c) = 1 := by
    rw [Complex.isometry_ofReal.dimH_image, hdim_int]
  exact ⟨h0_mem, hprin, hlog, hdim_img ▸ dimH_mono hsub⟩

#print axioms HorizonParity.cMax_gt_one
#print axioms HorizonParity.cSn_lt_one
#print axioms HorizonParity.parallelogram_rigidity
#print axioms HorizonParity.Mpq_norm_le_cMax
#print axioms HorizonParity.horizon_orbit_eq
#print axioms HorizonParity.horizon_empty_of_odd_p
#print axioms HorizonParity.horizon_iff_of_even_p
#print axioms HorizonParity.even_horizon_sibling_escape
#print axioms HorizonParity.even_horizon_multiplier
#print axioms HorizonParity.real_horizon_branch_split
#print axioms HorizonParity.cMax_four_three
#print axioms HorizonParity.flagship_four_three_neg_eight
#print axioms HorizonParity.rosette_two_cycle_mem_Mpq
#print axioms HorizonParity.even_q_interval_subset_Kpq
#print axioms HorizonParity.even_q_strict_trichotomy

end HorizonParity
