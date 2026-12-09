import Mathlib
import Transversality.Core

/-!
# Integrality of the critical orbit

If `v` is an additive valuation, `q < p`, and the orbit equations
`(z_j - a)^q = z_{j-1}^p` hold with `z_{l+n} = z_l`, then `v a >= 0` and
`v (z j) >= 0`.

The proof is the integer induction of the paper: assuming `v a < 0`, one
maintains `q^j * x_j = p^j * x`, `x_j < 0`, `x_j <= x`, where
`v (z j) = x_j`.
-/

namespace Transversality

open AddValuation

variable {K : Type*} [Field K]

/-- Extract an integer value from a negative valuation. -/
lemma exists_int_of_neg (v : AddValuation K (WithTop ℤ)) {x : K}
    (h : v x < 0) : ∃ n : ℤ, v x = (n : WithTop ℤ) ∧ n < 0 := by
  have hne : v x ≠ ⊤ := by
    intro htop
    rw [htop] at h
    exact not_top_lt h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  refine ⟨n, hn.symm, ?_⟩
  rw [← hn] at h
  exact WithTop.coe_lt_coe.mp h

/-- One integer step: if `q*y = p*x` and `x < 0`, then `y < x`. -/
lemma int_step {p q : ℕ} (hpq : q < p) (hq : 0 < q)
    {x y : ℤ} (hxy : (q : ℤ) * y = (p : ℤ) * x) (hx : x < 0) : y < x := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hp' : (q : ℤ) < (p : ℤ) := by exact_mod_cast hpq
  have hlt : (p : ℤ) * x < (q : ℤ) * x := by nlinarith
  have hqy : (q : ℤ) * y < (q : ℤ) * x := by rw [hxy]; exact hlt
  nlinarith

/-- Integrality of the critical orbit. -/
theorem integrality (v : AddValuation K (WithTop ℤ))
    {p q : ℕ} (hpq : q < p) (hp : 0 < p) (hq : 0 < q)
    {a : K} {z : ℕ → K} {ell n : ℕ}
    (hn : 0 < n)
    (hz0 : z 0 = a)
    (hstep : ∀ j, 1 ≤ j → j ≤ ell + n → (z j - a) ^ q = (z (j - 1)) ^ p)
    (hclosure : z (ell + n) = z ell)
    (hznz : ∀ j, j ≤ ell + n → z j ≠ 0)
    (hzna : ∀ j, 1 ≤ j → j ≤ ell + n → z j ≠ a) :
    0 ≤ v a ∧ ∀ j, j ≤ ell + n → 0 ≤ v (z j) := by
  have hva : 0 ≤ v a := by
    by_contra h
    have hneg : v a < 0 := lt_of_not_ge h
    obtain ⟨x, hx, hxneg⟩ := exists_int_of_neg v hneg
    have key : ∀ j, j ≤ ell + n → ∃ xj : ℤ,
        v (z j) = (xj : WithTop ℤ) ∧ xj < 0 ∧ xj ≤ x ∧
          (q : ℤ) ^ j * xj = (p : ℤ) ^ j * x := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨x, ?_, hxneg, le_rfl, by simp⟩
        simpa [hz0] using hx
      | succ j ih =>
        have hjle : j ≤ ell + n := by omega
        obtain ⟨xj, hxj, hxjneg, hxjle, hxjk⟩ := ih hjle
        have hj1 : 1 ≤ j + 1 := by omega
        have hj1le : j + 1 ≤ ell + n := by omega
        have hstepj := hstep (j + 1) hj1 hj1le
        have hval : (q : ℕ) • v (z (j + 1) - a) =
            (p : ℕ) • v (z j) := by
          have := congrArg v hstepj
          simpa [AddValuation.map_pow] using this
        have hne : v (z (j + 1) - a) ≠ ⊤ := by
          rw [AddValuation.ne_top_iff]
          exact sub_ne_zero.mpr (hzna (j + 1) hj1 hj1le)
        obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hne
        have hxy : (q : ℤ) * y = (p : ℤ) * xj := by
          have hval3 := hval
          rw [← hy, hxj] at hval3
          rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul] at hval3
          have hval4 : ((q : ℤ) * y : WithTop ℤ) =
              ((p : ℤ) * xj : WithTop ℤ) := by
            simpa [nsmul_eq_mul] using hval3
          exact WithTop.coe_inj.mp hval4
        have hyx : y < x := by
          have hyxj : y < xj := int_step hpq hq hxy hxjneg
          exact lt_of_lt_of_le hyxj hxjle
        have hyneg : y < 0 := lt_trans hyx hxneg
        have hzval : v (z (j + 1)) = (y : WithTop ℤ) := by
          have hz : z (j + 1) = a + (z (j + 1) - a) := by ring
          have hyx' : (y : WithTop ℤ) < (x : WithTop ℤ) :=
            WithTop.coe_lt_coe.mpr hyx
          have hdistinct : v a ≠ v (z (j + 1) - a) := by
            rw [hx, ← hy]
            exact ne_of_gt hyx'
          rw [hz, AddValuation.map_add_of_distinct_val v hdistinct]
          rw [hx, ← hy]
          exact min_eq_right (le_of_lt hyx')
        refine ⟨y, hzval, hyneg, le_of_lt hyx, ?_⟩
        calc
          (q : ℤ) ^ (j + 1) * y = (q : ℤ) ^ j * ((q : ℤ) * y) := by ring
          _ = (q : ℤ) ^ j * ((p : ℤ) * xj) := by rw [hxy]
          _ = (p : ℤ) * ((q : ℤ) ^ j * xj) := by ring
          _ = (p : ℤ) * ((p : ℤ) ^ j * x) := by rw [hxjk]
          _ = (p : ℤ) ^ (j + 1) * x := by rw [pow_succ]; ring
    -- final contradiction
    obtain ⟨xln, hxln, _, _, hxlnk⟩ := key (ell + n) (by omega)
    obtain ⟨xl, hxl, _, _, hxlk⟩ := key ell (by omega)
    have hxeq : xln = xl := by
      rw [← WithTop.coe_inj]
      rw [← hxln, hclosure, hxl]
    have h1 : (q : ℤ) ^ (ell + n) * xl = (p : ℤ) ^ (ell + n) * x := by
      rw [← hxeq]
      exact hxlnk
    have h3 : (p : ℤ) ^ (ell + n) * x = (q : ℤ) ^ n * (p : ℤ) ^ ell * x := by
      calc
        (p : ℤ) ^ (ell + n) * x = (q : ℤ) ^ (ell + n) * xl := h1.symm
        _ = (q : ℤ) ^ n * ((q : ℤ) ^ ell * xl) := by rw [pow_add]; ring
        _ = (q : ℤ) ^ n * ((p : ℤ) ^ ell * x) := by rw [hxlk]
        _ = (q : ℤ) ^ n * (p : ℤ) ^ ell * x := by ring
    have h4 : ((p : ℤ) ^ ell * ((p : ℤ) ^ n - (q : ℤ) ^ n)) * x = 0 := by
      have h3' := h3
      rw [pow_add] at h3'
      nlinarith
    have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0] at hx
      simp at hx
      rw [hx] at hneg
      exact (lt_irrefl (0 : WithTop ℤ)) hneg
    have hpnq : (p : ℤ) ^ n ≠ (q : ℤ) ^ n := by
      intro h
      have hnat : p ^ n = q ^ n := by exact_mod_cast h
      have hpq_eq : p = q := Nat.pow_left_injective hn.ne' hnat
      omega
    have hpos : (0 : ℤ) < (p : ℤ) ^ ell := by positivity
    have hzero : ((p : ℤ) ^ n - (q : ℤ) ^ n) = 0 := by
      by_contra hne
      have hpl : ((p : ℤ) ^ ell) ≠ 0 := by positivity
      have hprod : ((p : ℤ) ^ ell * ((p : ℤ) ^ n - (q : ℤ) ^ n)) ≠ 0 :=
        mul_ne_zero hpl hne
      exact (mul_ne_zero hprod hx0) (by simpa using h4)
    exact hpnq (by linarith)
  refine ⟨hva, ?_⟩
  intro j hj
  induction j with
  | zero => simpa [hz0] using hva
  | succ j ih =>
    have hjle : j ≤ ell + n := by omega
    have hprev : 0 ≤ v (z j) := ih hjle
    have hj1 : 1 ≤ j + 1 := by omega
    have hj1le : j + 1 ≤ ell + n := by omega
    have hstepj := hstep (j + 1) hj1 hj1le
    have hval : (q : ℕ) • v (z (j + 1) - a) = (p : ℕ) • v (z j) := by
      have := congrArg v hstepj
      simpa [AddValuation.map_pow] using this
    have hne : v (z (j + 1) - a) ≠ ⊤ := by
      rw [AddValuation.ne_top_iff]
      exact sub_ne_zero.mpr (hzna (j + 1) hj1 hj1le)
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hne
    have hne_j : v (z j) ≠ ⊤ := by
      rw [AddValuation.ne_top_iff]
      exact hznz j hjle
    obtain ⟨xj, hxj⟩ := WithTop.ne_top_iff_exists.mp hne_j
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
    have hy_nonneg : 0 ≤ y := by
      have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hp' : (0 : ℤ) ≤ (p : ℤ) := by exact_mod_cast Nat.zero_le p
      nlinarith
    have hzval : 0 ≤ v (z (j + 1)) := by
      have hz : z (j + 1) = a + (z (j + 1) - a) := by ring
      rw [hz]
      exact le_trans (le_min hva (by rw [← hy]; exact WithTop.coe_le_coe.mpr hy_nonneg))
        (AddValuation.map_add v a (z (j + 1) - a))
    exact hzval

end Transversality
