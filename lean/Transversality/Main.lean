import Mathlib
import Transversality.Core
import Transversality.Integrality

/-!
# The transversality theorem: valuation core

This file combines the orbit integrality, the smallness of the branch
derivatives, the unit congruence, and the seam factorization into the
nonvanishing theorem

`V_{l+n} - V_l != 0`

under the cyclotomic-prime hypothesis `v (eta - 1) < v p`.
-/

namespace Transversality

open AddValuation

variable {K : Type*} [Field K]

/-- The branch multipliers are `p`-adically small. -/
lemma small_derivative (v : AddValuation K (WithTop ℤ))
    {p q : ℕ} (hpq : q < p) (hq : 0 < q)
    (hq0 : v (q : K) = 0)
    {a : K} {z : ℕ → K} {ell n : ℕ}
    (hstep : ∀ j, 1 ≤ j → j ≤ ell + n → (z j - a) ^ q = (z (j - 1)) ^ p)
    (hznz : ∀ j, j ≤ ell + n → z j ≠ 0)
    (hzna : ∀ j, 1 ≤ j → j ≤ ell + n → z j ≠ a)
    (hint : ∀ j, j ≤ ell + n → 0 ≤ v (z j))
    {j : ℕ} (hj : 1 ≤ j) (hjle : j ≤ ell + n) :
    v (p : K) ≤ v (D ((p : K) / (q : K)) a z j) := by
  have hprev : 0 ≤ v (z (j - 1)) := hint (j - 1) (by omega)
  have hval : (q : ℕ) • v (z j - a) = (p : ℕ) • v (z (j - 1)) := by
    have := congrArg v (hstep j hj hjle)
    simpa [AddValuation.map_pow] using this
  have hne_z : v (z (j - 1)) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    exact hznz (j - 1) (by omega)
  obtain ⟨xj, hxj⟩ := WithTop.ne_top_iff_exists.mp hne_z
  have hne_y : v (z j - a) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    exact sub_ne_zero.mpr (hzna j hj hjle)
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hne_y
  have hxj_nonneg : 0 ≤ xj := by
    rw [← hxj] at hprev
    exact WithTop.coe_le_coe.mp hprev
  have hxy : (q : ℤ) * y = (p : ℤ) * xj := by
    have hval3 := hval
    rw [← hy, ← hxj] at hval3
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at hval3
    have hval4 : ((q : ℤ) * y : WithTop ℤ) =
        ((p : ℤ) * xj : WithTop ℤ) := by
      simpa [nsmul_eq_mul] using hval3
    exact WithTop.coe_inj.mp hval4
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hpq' : (q : ℤ) ≤ (p : ℤ) := by exact_mod_cast le_of_lt hpq
  have hy_ge : xj ≤ y := by nlinarith
  -- v(D) = v(p/q) + v(z j - a) - v(z (j-1))
  have hr : v ((p : K) / (q : K)) = v (p : K) - v (q : K) :=
    AddValuation.map_div v
  have hDval : v (D ((p : K) / (q : K)) a z j) =
      v (p : K) + (y : WithTop ℤ) - (xj : WithTop ℤ) := by
    rw [D, AddValuation.map_div, AddValuation.map_mul]
    rw [hr, hq0, sub_zero]
    rw [← hy, ← hxj]
  rw [hDval]
  have hdiff : (0 : WithTop ℤ) ≤ (y : WithTop ℤ) - (xj : WithTop ℤ) := by
    rw [show (y : WithTop ℤ) - (xj : WithTop ℤ) =
      ((y - xj : ℤ) : WithTop ℤ) from
      (WithTop.LinearOrderedAddCommGroup.coe_sub (a := y) (b := xj)).symm]
    exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hy_ge)
  calc
    v (p : K) = v (p : K) + 0 := by rw [add_zero]
    _ ≤ v (p : K) + ((y : WithTop ℤ) - (xj : WithTop ℤ)) := by gcongr
    _ = v (p : K) + (y : WithTop ℤ) - (xj : WithTop ℤ) := by rw [add_sub_assoc]

/-- The `V_j` are units congruent to `1` modulo `p`. -/
lemma unit_congruence (v : AddValuation K (WithTop ℤ))
    {p q : ℕ} (hp0 : 0 < v (p : K))
    {a : K} {z : ℕ → K} {L : ℕ}
    (hsmall : ∀ j, 1 ≤ j → j ≤ L →
      v (p : K) ≤ v (D ((p : K) / (q : K)) a z j)) :
    ∀ j, j ≤ L → v (p : K) ≤ v (V ((p : K) / (q : K)) a z j - 1) := by
  intro j hj
  induction j with
  | zero =>
    simp only [V_zero, sub_self, AddValuation.map_zero]
    exact le_top
  | succ j ih =>
    rw [V_succ]
    have hjle : j ≤ L := by omega
    have hD : v (p : K) ≤ v (D ((p : K) / (q : K)) a z (j + 1)) :=
      hsmall (j + 1) (by omega) (by omega)
    -- v (V j) = 0
    have hVj : v (V ((p : K) / (q : K)) a z j) = 0 := by
      have hsplit : V ((p : K) / (q : K)) a z j =
          1 + (V ((p : K) / (q : K)) a z j - 1) := by ring
      rw [hsplit, AddValuation.map_add_of_distinct_val v, AddValuation.map_one]
      · rw [min_eq_left (le_of_lt (lt_of_lt_of_le (show (0 : WithTop ℤ) < v (p : K) from hp0) (ih hjle)))]
      · rw [AddValuation.map_one]
        have hgt : (0 : WithTop ℤ) < v (V ((p : K) / (q : K)) a z j - 1) :=
          lt_of_lt_of_le (show (0 : WithTop ℤ) < v (p : K) from hp0) (ih hjle)
        exact ne_of_lt hgt
    have hcalc : (1 + D ((p : K) / (q : K)) a z (j + 1) *
        V ((p : K) / (q : K)) a z j) - 1 =
        D ((p : K) / (q : K)) a z (j + 1) *
          V ((p : K) / (q : K)) a z j := by ring
    rw [hcalc, AddValuation.map_mul, hVj, add_zero]
    exact hD


/-- The transversality core: the seam factorization plus the valuation
estimates give `V_{l+n} - V_l != 0`, conditional on a prime with
`v (eta - 1) < v p`. -/
theorem transversality_core (v : AddValuation K (WithTop ℤ)) [CharZero K]
    {p q : ℕ} (hpq : q < p) (hp : 0 < p) (hq : 0 < q)
    (hq0 : v (q : K) = 0) (hp0 : 0 < v (p : K))
    {a : K} {z : ℕ → K} {ell n : ℕ}
    (hell : 0 < ell) (hn : 0 < n)
    (hz0 : z 0 = a)
    (hstep : ∀ j, 1 ≤ j → j ≤ ell + n → (z j - a) ^ q = (z (j - 1)) ^ p)
    (hclosure : z (ell + n) = z ell)
    (hznz : ∀ j, j ≤ ell + n → z j ≠ 0)
    (hzna : ∀ j, 1 ≤ j → j ≤ ell + n → z j ≠ a)
    {eta : K} (heta : eta = z (ell + n - 1) / z (ell - 1))
    (heta_pow : eta ^ p = 1) (heta_ne : eta ≠ 1)
    (hprime : v (eta - 1) < v (p : K)) :
    V ((p : K) / (q : K)) a z (ell + n) -
      V ((p : K) / (q : K)) a z ell ≠ 0 := by
  let r : K := (p : K) / (q : K)
  have hint := integrality v hpq hp hq hn hz0 hstep hclosure hznz hzna
  have hsmall : ∀ j, 1 ≤ j → j ≤ ell + n → v (p : K) ≤ v (D r a z j) := by
    intro j hj hjle
    exact small_derivative v hpq hq hq0 hstep hznz hzna hint.2 hj hjle
  have hunit : ∀ j, j ≤ ell + n → v (p : K) ≤ v (V r a z j - 1) :=
    unit_congruence v hp0 hsmall
  have heta0 : eta ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne'] at heta_pow
    exact zero_ne_one heta_pow
  have hz_l1 : z (ell - 1) ≠ 0 := hznz (ell - 1) (by omega)
  have hz_ln1 : z (ell + n - 1) ≠ 0 := hznz (ell + n - 1) (by omega)
  have hD : D r a z (ell + n) = D r a z ell / eta := by
    rw [D, D, heta, hclosure]
    field_simp [hz_l1, hz_ln1]
  have hfac := factorization r a eta z hell hn heta0 hD
  -- eta is a unit
  have heta_v : v eta = 0 := by
    have hpow : v (eta ^ p) = v (1 : K) := by rw [heta_pow]
    rw [AddValuation.map_pow, AddValuation.map_one] at hpow
    have hne : v eta ≠ ⊤ := by
      rw [AddValuation.ne_top_iff]
      exact heta0
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← he] at hpow
    rw [← WithTop.coe_nsmul, nsmul_eq_mul] at hpow
    have heq : ((p : ℤ) * e : ℤ) = 0 := by
      exact WithTop.coe_inj.mp hpow
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have he0 : e = 0 := by nlinarith
    rw [← he, he0]
    rfl
  -- unit bounds
  have hunit_ln : v (p : K) ≤ v (V r a z (ell + n - 1) - 1) :=
    hunit (ell + n - 1) (by omega)
  have hunit_l : v (p : K) ≤ v (V r a z (ell - 1) - 1) :=
    hunit (ell - 1) (by omega)
  -- bracket
  have hbracket : v (p : K) ≤
      v ((V r a z (ell + n - 1) - 1) - eta * (V r a z (ell - 1) - 1)) := by
    have h2 : v (p : K) ≤ v (eta * (V r a z (ell - 1) - 1)) := by
      rw [AddValuation.map_mul, heta_v, zero_add]
      exact hunit_l
    exact le_trans (le_min hunit_ln h2) (AddValuation.map_sub v _ _)
  -- leading term
  have hlead : v (1 - eta) = v (eta - 1) := by
    rw [show (1 : K) - eta = -(eta - 1) by ring, AddValuation.map_neg]
  have hdistinct : v (1 - eta) ≠
      v ((V r a z (ell + n - 1) - 1) - eta * (V r a z (ell - 1) - 1)) := by
    rw [hlead]
    exact ne_of_lt (lt_of_lt_of_le hprime hbracket)
  have hsum : v ((1 - eta) +
      ((V r a z (ell + n - 1) - 1) - eta * (V r a z (ell - 1) - 1))) =
      v (1 - eta) := by
    rw [AddValuation.map_add_of_distinct_val v hdistinct]
    rw [min_eq_left]
    rw [hlead]
    exact le_of_lt (lt_of_lt_of_le hprime hbracket)
  -- factorization and valuation
  have hsecond : V r a z (ell + n - 1) - eta * V r a z (ell - 1) =
      (1 - eta) +
        ((V r a z (ell + n - 1) - 1) - eta * (V r a z (ell - 1) - 1)) := by
    ring
  have hval : v (V r a z (ell + n) - V r a z ell) =
      v (D r a z ell) + v (eta - 1) := by
    rw [hfac, hsecond, AddValuation.map_mul, hsum, hlead,
      AddValuation.map_div, heta_v, sub_zero]
  -- nonvanishing
  intro hzero
  have htop : v (V r a z (ell + n) - V r a z ell) = ⊤ := by
    rw [hzero, AddValuation.map_zero]
  rw [hval] at htop
  have hDne : v (D r a z ell) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    rw [D]
    have hr : r ≠ 0 := by
      rw [show r = (p : K) / (q : K) from rfl]
      exact div_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hq.ne')
    have hza : z ell - a ≠ 0 :=
      sub_ne_zero.mpr (hzna ell (by omega) (by omega))
    exact div_ne_zero (mul_ne_zero hr hza) hz_l1
  have hene : v (eta - 1) ≠ ⊤ := by
    rw [AddValuation.ne_top_iff]
    exact sub_ne_zero.mpr heta_ne
  exact (WithTop.add_ne_top.mpr ⟨hDne, hene⟩) htop

end Transversality
