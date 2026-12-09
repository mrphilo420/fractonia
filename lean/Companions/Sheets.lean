import Mathlib

/-!
# The q-sheet structure of the rational-exponent Riemann view

For `p = m/q` in lowest terms, lift `k` has phase `2π p k`. This file proves
the two facts the view relies on:

* `phase_period` — lifts `k` and `k+q` differ by `2π m`, so the surface closes
  after `q` turns;
* `phase_injective` — for `0 ≤ j, k < q` the phases differ by a multiple of
  `2π` only when `j = k`, so there are exactly `q` distinct sheets.
-/

namespace GlynnSheets

noncomputable def phase (m q : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (m : ℝ) * (k : ℝ) / (q : ℝ)

theorem phase_period (m q : ℕ) (hq : 0 < q) (k : ℤ) :
    phase m q (k + (q : ℤ)) = phase m q k + 2 * Real.pi * (m : ℝ) := by
  unfold phase
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

theorem phase_injective (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (hmq : Nat.Coprime m q) {j k : ℤ}
    (hj0 : 0 ≤ j) (hjq : j < q) (hk0 : 0 ≤ k) (hkq : k < q)
    (h : ∃ n : ℤ, phase m q j - phase m q k = 2 * Real.pi * n) : j = k := by
  obtain ⟨n, hn⟩ := h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  -- divide the phase identity by 2π
  have key : (m : ℝ) * ((j : ℝ) - (k : ℝ)) = (q : ℝ) * (n : ℝ) := by
    unfold phase at hn
    field_simp at hn
    nlinarith [hn]
  -- the same identity over ℤ
  have hInt : (m : ℤ) * (j - k) = (q : ℤ) * n := by
    have : (((m : ℤ) * (j - k) : ℤ) : ℝ) = (((q : ℤ) * n : ℤ) : ℝ) := by
      push_cast
      linarith [key]
    exact_mod_cast this
  -- q divides m*(j-k)
  have hdvd : (q : ℤ) ∣ (m : ℤ) * (j - k) := ⟨n, by linarith [hInt]⟩
  -- coprimality removes m
  have hcop : IsCoprime (m : ℤ) (q : ℤ) := by
    exact_mod_cast hmq
  have hq_dvd : (q : ℤ) ∣ (j - k) := hcop.symm.dvd_of_dvd_mul_left hdvd
  -- and |j-k| < q, so j-k = 0
  have hjq' : j - k < q := by omega
  have hkq' : -(q : ℤ) < j - k := by omega
  obtain ⟨t, ht⟩ := hq_dvd
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hjlk_lt : j - k < (q : ℤ) := by omega
  have hjlk_gt : -(q : ℤ) < j - k := by omega
  have ht0 : t = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hneg | hpos
    · have hle : t ≤ -1 := by omega
      have hmul : (q : ℤ) * t ≤ (q : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hqpos)
      nlinarith [ht]
    · have hge : 1 ≤ t := by omega
      have hmul : (q : ℤ) * 1 ≤ (q : ℤ) * t :=
        mul_le_mul_of_nonneg_left hge (le_of_lt hqpos)
      nlinarith [ht]
  subst ht0
  omega

/-- The surface of lift `k + q` is the surface of lift `k`: the phase differs
by `2π m`, so every height agrees. -/
theorem sheet_period (m q : ℕ) (hq : 0 < q) (t : ℝ) (k : ℤ) :
    Real.cos ((m : ℝ) / (q : ℝ) * t + phase m q (k + (q : ℤ)))
      = Real.cos ((m : ℝ) / (q : ℝ) * t + phase m q k) := by
  rw [phase_period m q hq k]
  have hassoc :
      (m : ℝ) / (q : ℝ) * t + (phase m q k + 2 * Real.pi * (m : ℝ))
        = ((m : ℝ) / (q : ℝ) * t + phase m q k) + (m : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [hassoc]
  exact Real.cos_add_int_mul_two_pi _ _

#print axioms GlynnSheets.phase_period
#print axioms GlynnSheets.phase_injective
#print axioms GlynnSheets.sheet_period

end GlynnSheets
