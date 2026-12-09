import Mathlib
import Core.GlynnCorrespondence
import Core.GlynnLog
import Core.GlynnDisks
/-!
# The escape radius

For `x > 4/9`, `f(x) = sqrt(x^3) - x` is strictly increasing (derivative
`(3/2) sqrt x - 1 > 0`). Hence if `sqrt(rho^3) - rho = ‖c‖` and `‖z‖ > rho`,
the orbit of the log branch grows by a fixed positive amount at every step and
is unbounded.
-/

namespace GlynnEscape

open Real

/-- `f(x) = sqrt(x^3) - x` is strictly increasing on `(4/9, ∞)`. -/
theorem strictMono_f : StrictMonoOn (fun x : ℝ => Real.sqrt (x^3) - x) (Set.Ioi (4/9)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · fun_prop
  · intro x hx
    have hx' : (4/9:ℝ) < x := by simpa using hx
    have hx0 : (0:ℝ) < x := by linarith
    have hsq : Real.sqrt (x^3) = x * Real.sqrt x := by
      rw [show x^3 = x^2 * x by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hx0)]
    have hderiv : HasDerivAt (fun y : ℝ => Real.sqrt (y^3) - y)
        ((3*x^2) / (2 * Real.sqrt (x^3)) - 1) x := by
      have h1 : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
        simpa using (hasDerivAt_pow 3 x)
      have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (y^3))
          ((3*x^2) / (2 * Real.sqrt (x^3))) x :=
        h1.sqrt (pow_ne_zero 3 (ne_of_gt hx0))
      exact h2.sub (hasDerivAt_id x)
    have hval : (3*x^2) / (2 * Real.sqrt (x^3)) - 1 = (3/2) * Real.sqrt x - 1 := by
      rw [hsq]
      have hxne : x ≠ 0 := ne_of_gt hx0
      have hsne : Real.sqrt x ≠ 0 := by positivity
      field_simp
      nlinarith [Real.sq_sqrt (le_of_lt hx0)]
    rw [hderiv.deriv, hval]
    have hsqrt : Real.sqrt x > 2/3 := by
      have h43 : Real.sqrt ((4/9:ℝ)) = 2/3 := by
        rw [show (4/9:ℝ) = (2/3)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h43]
      exact Real.sqrt_lt_sqrt (by norm_num) hx'
    nlinarith

/-- Reverse triangle: the log branch is at least `sqrt(‖z‖^3) - ‖c‖` away from 0. -/
theorem one_step_lower (c z : ℂ) :
    Real.sqrt (‖z‖ ^ 3) - ‖c‖ ≤ ‖GlynnLog.gLog c z‖ := by
  have h1 : ‖GlynnLog.gLog c z - c‖ ≤ ‖GlynnLog.gLog c z‖ + ‖c‖ := by
    have h := norm_add_le (GlynnLog.gLog c z) (-c)
    simpa [sub_eq_add_neg] using h
  have h2 : GlynnLog.gLog c z - c = z ^ ((3 : ℂ) / 2) := by
    unfold GlynnLog.gLog
    ring
  rw [h2] at h1
  have h3 : ‖z ^ ((3 : ℂ) / 2)‖ = ‖z‖ ^ ((3 : ℝ) / 2) := by
    simpa using Complex.norm_cpow_real z ((3 : ℝ) / 2)
  rw [h3, GlynnDisks.rpow_three_halves_eq_sqrt (norm_nonneg z)] at h1
  linarith

/-- Linear growth of the norm along the orbit. -/
theorem escape_growth (c z : ℂ) (rho : ℝ)
    (hrho : (4/9 : ℝ) < rho) (hroot : Real.sqrt (rho ^ 3) - rho = ‖c‖)
    (hz : rho < ‖z‖) :
    ∀ k : ℕ,
      ‖z‖ + k * (Real.sqrt (‖z‖ ^ 3) - ‖z‖ - ‖c‖) ≤ ‖(GlynnLog.gLog c)^[k] z‖ := by
  set a : ℝ := ‖z‖ with ha
  set d : ℝ := Real.sqrt (a ^ 3) - a - ‖c‖ with hd
  have ha4 : (4/9 : ℝ) < a := lt_trans hrho hz
  have hdpos : 0 < d := by
    have hlt : Real.sqrt (rho ^ 3) - rho < Real.sqrt (a ^ 3) - a :=
      strictMono_f (Set.mem_Ioi.mpr hrho) (Set.mem_Ioi.mpr ha4) hz
    rw [hroot] at hlt
    simp only [hd]
    linarith
  intro k
  induction k with
  | zero => simp [ha]
  | succ k ih =>
      have hkd : (0:ℝ) ≤ (k:ℝ) * d := by positivity
      have hak : a + k * d ≤ ‖(GlynnLog.gLog c)^[k] z‖ := ih
      have hw4 : (4/9 : ℝ) < ‖(GlynnLog.gLog c)^[k] z‖ := by nlinarith [ha4, hkd, hak]
      have hlow := one_step_lower c ((GlynnLog.gLog c)^[k] z)
      have hmono : Real.sqrt (a ^ 3) - a ≤
          Real.sqrt (‖(GlynnLog.gLog c)^[k] z‖ ^ 3) - ‖(GlynnLog.gLog c)^[k] z‖ :=
        strictMono_f.monotoneOn (Set.mem_Ioi.mpr ha4) (Set.mem_Ioi.mpr hw4)
          (by linarith)
      have hd' : d = Real.sqrt (a ^ 3) - a - ‖c‖ := hd
      have h1 : d + ‖(GlynnLog.gLog c)^[k] z‖ ≤
          ‖GlynnLog.gLog c ((GlynnLog.gLog c)^[k] z)‖ := by
        calc d + ‖(GlynnLog.gLog c)^[k] z‖
            = (Real.sqrt (a ^ 3) - a - ‖c‖) + ‖(GlynnLog.gLog c)^[k] z‖ := by rw [hd']
          _ ≤ (Real.sqrt (‖(GlynnLog.gLog c)^[k] z‖ ^ 3)
                - ‖(GlynnLog.gLog c)^[k] z‖ - ‖c‖)
                + ‖(GlynnLog.gLog c)^[k] z‖ := by nlinarith [hmono]
          _ = Real.sqrt (‖(GlynnLog.gLog c)^[k] z‖ ^ 3) - ‖c‖ := by ring
          _ ≤ ‖GlynnLog.gLog c ((GlynnLog.gLog c)^[k] z)‖ := hlow
      have h2 : a + (↑(k + 1) : ℝ) * d ≤ d + ‖(GlynnLog.gLog c)^[k] z‖ := by
        have hid : a + (↑(k + 1) : ℝ) * d = (a + k * d) + d := by
          push_cast
          ring
        rw [hid]
        linarith [hak]
      rw [Function.iterate_succ_apply']
      exact le_trans h2 h1

/-- If `‖z‖ > rho`, the log-branch orbit is unbounded, so `z ∉ G_c`. -/
theorem log_escape (c z : ℂ) (rho : ℝ)
    (hrho : (4/9 : ℝ) < rho) (hroot : Real.sqrt (rho ^ 3) - rho = ‖c‖)
    (hz : rho < ‖z‖) :
    ¬ ∃ R : ℝ, ∀ k : ℕ, ‖(GlynnLog.gLog c)^[k] z‖ ≤ R := by
  rintro ⟨R, hR⟩
  set a : ℝ := ‖z‖ with ha
  set d : ℝ := Real.sqrt (a ^ 3) - a - ‖c‖ with hd
  have ha4 : (4/9 : ℝ) < a := lt_trans hrho hz
  have hdpos : 0 < d := by
    have hlt : Real.sqrt (rho ^ 3) - rho < Real.sqrt (a ^ 3) - a :=
      strictMono_f (Set.mem_Ioi.mpr hrho) (Set.mem_Ioi.mpr ha4) hz
    rw [hroot] at hlt
    simp only [hd]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - a) / d)
  have hlin := escape_growth c z rho hrho hroot hz k
  have hkgt : R < a + k * d := by
    rw [div_lt_iff₀ hdpos] at hk
    linarith
  linarith [hR k]

/-- Any branch of the `n`-th correspondence satisfies the lower bound. -/
theorem branchN_lower (n : ℕ) (hn : 0 < n) (c z w : ℂ)
    (h : GlynnCorrespondence.BranchN n c z w) :
    Real.sqrt (‖z‖ ^ 3) - ‖c‖ ≤ ‖w‖ := by
  unfold GlynnCorrespondence.BranchN at h
  have hnorm : ‖w - c‖ ^ (2 * n) = ‖z‖ ^ (3 * n) := by
    rw [← norm_pow, h, norm_pow]
  have hsq : ‖w - c‖ ^ 2 = ‖z‖ ^ 3 := by
    have h2 : (‖w - c‖ ^ 2) ^ n = (‖z‖ ^ 3) ^ n := by
      rw [← pow_mul, ← pow_mul]
      exact hnorm
    exact (pow_left_inj₀ (by positivity) (by positivity) hn.ne').1 h2
  have hnorm' : ‖w - c‖ = Real.sqrt (‖z‖ ^ 3) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)]
    exact hsq.symm
  have h1 : ‖w - c‖ ≤ ‖w‖ + ‖c‖ := by
    have := norm_add_le w (-c)
    simpa [sub_eq_add_neg] using this
  linarith

/-- Any branch satisfies the lower bound `sqrt(‖z‖^3) - ‖c‖`. -/
theorem branch_lower (c z w : ℂ) (h : (w - c) ^ 2 = z ^ 3) :
    Real.sqrt (‖z‖ ^ 3) - ‖c‖ ≤ ‖w‖ := by
  have hsq : ‖w - c‖ ^ 2 = ‖z‖ ^ 3 := by
    rw [← norm_pow, h, norm_pow]
  have hnorm : ‖w - c‖ = Real.sqrt (‖z‖ ^ 3) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)]
    exact hsq.symm
  have h1 : ‖w - c‖ ≤ ‖w‖ + ‖c‖ := by
    have := norm_add_le w (-c)
    simpa [sub_eq_add_neg] using this
  linarith

/-- No point outside the escape radius belongs to `K n c`. -/
theorem K_escape (n : ℕ) (hn : 0 < n) (c z : ℂ) (rho : ℝ)
    (hrho : (4/9 : ℝ) < rho) (hroot : Real.sqrt (rho ^ 3) - rho = ‖c‖)
    (hz : rho < ‖z‖) : z ∉ GlynnCorrespondence.K n c := by
  rintro ⟨u, h0, hb, R, hR⟩
  set a : ℝ := ‖z‖ with ha
  set d : ℝ := Real.sqrt (a ^ 3) - a - ‖c‖ with hd
  have ha4 : (4/9 : ℝ) < a := lt_trans hrho hz
  have hdpos : 0 < d := by
    have hlt : Real.sqrt (rho ^ 3) - rho < Real.sqrt (a ^ 3) - a :=
      strictMono_f (Set.mem_Ioi.mpr hrho) (Set.mem_Ioi.mpr ha4) hz
    rw [hroot] at hlt
    simp only [hd]
    linarith
  have hgrowth : ∀ k : ℕ, a + k * d ≤ ‖u k‖ := by
    intro k
    induction k with
    | zero => simp [ha, h0]
    | succ k ih =>
        have hkd : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
        have hk4 : (4/9 : ℝ) < ‖u k‖ := by nlinarith [ha4, hkd, ih]
        have hlow := branchN_lower n hn c (u k) (u (k + 1)) (hb k)
        have hmono : Real.sqrt (a ^ 3) - a ≤
            Real.sqrt (‖u k‖ ^ 3) - ‖u k‖ :=
          strictMono_f.monotoneOn (Set.mem_Ioi.mpr ha4) (Set.mem_Ioi.mpr hk4)
            (by nlinarith [ha4, hkd, ih])
        have h1 : d + ‖u k‖ ≤ ‖u (k + 1)‖ := by
          calc d + ‖u k‖ = (Real.sqrt (a ^ 3) - a - ‖c‖) + ‖u k‖ := by rw [hd]
            _ ≤ (Real.sqrt (‖u k‖ ^ 3) - ‖u k‖ - ‖c‖) + ‖u k‖ := by nlinarith [hmono]
            _ = Real.sqrt (‖u k‖ ^ 3) - ‖c‖ := by ring
            _ ≤ ‖u (k + 1)‖ := hlow
        have h2 : a + (k + 1) * d ≤ d + ‖u k‖ := by
          have hid : a + (k + 1) * d = (a + k * d) + d := by ring
          rw [hid]
          linarith [ih]
        push_cast
        linarith [h1, h2]
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - a) / d)
  have hkgt : R < a + k * d := by
    rw [div_lt_iff₀ hdpos] at hk
    linarith
  linarith [hgrowth k, hR k]


/-- There is an escape radius `rho > 4/9` with
`sqrt(rho^3) - rho = ‖c‖`. -/
theorem exists_escape_radius (c : ℂ) :
    ∃ rho : ℝ, (4/9 : ℝ) < rho ∧ Real.sqrt (rho^3) - rho = ‖c‖ := by
  set M : ℝ := ‖c‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg c
  let N : ℝ := (M + 2)^2
  have hN1 : 1 < N := by
    have h1 : (1 : ℝ) < M + 2 := by linarith
    have h2 : (1 : ℝ) < (M + 2) ^ 2 := by nlinarith
    simpa [N] using h2
  have hNpos : 0 < N := by linarith
  have hsqrtN : Real.sqrt N = M + 2 := by
    dsimp [N]
    rw [Real.sqrt_sq (by linarith : 0 ≤ M + 2)]
  have hfN : M < Real.sqrt (N^3) - N := by
    have hcube : Real.sqrt (N^3) = N * Real.sqrt N := by
      rw [show N^3 = N^2 * N by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hNpos)]
    rw [hcube, hsqrtN]
    nlinarith [hN1, hM0]
  have hfa : Real.sqrt ((4/9 : ℝ)^3) - (4/9) = -4/27 := by
    have hsqrt : Real.sqrt ((4/9 : ℝ)^3) = 8/27 := by
      rw [show (4/9 : ℝ)^3 = (8/27)^2 by norm_num]
      rw [Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  have hcont : ContinuousOn (fun x : ℝ => Real.sqrt (x^3) - x) (Set.Icc (4/9) N) := by
    fun_prop
  have hmem : M ∈ Set.Icc (Real.sqrt ((4/9 : ℝ)^3) - (4/9)) (Real.sqrt (N^3) - N) := by
    constructor
    · change Real.sqrt ((4/9 : ℝ)^3) - (4/9) ≤ M
      rw [hfa]; linarith
    · linarith
  obtain ⟨rho, hrhoI, hrho⟩ :=
    intermediate_value_Icc (by linarith : (4/9:ℝ) ≤ N) hcont hmem
  refine ⟨rho, ?_, hrho⟩
  rcases hrhoI with ⟨h1, h2⟩
  rcases lt_or_eq_of_le h1 with hlt | heq
  · exact hlt
  · exfalso
    have h0 : Real.sqrt ((4/9 : ℝ)^3) - (4/9) = M := by
      simpa [heq] using hrho
    rw [hfa] at h0
    linarith

/-- **`K n c` is compact.** The bounded-orbit set is the projection of a
closed subset of the compact product of the closed ball of radius `rho`. -/
theorem K_compact (n : ℕ) (hn : 0 < n) (c : ℂ) :
    IsCompact (GlynnCorrespondence.K n c) := by
  obtain ⟨rho, hrho, hroot⟩ := exists_escape_radius c
  let S : Set (ℕ → ℂ) :=
    {u | (∀ k, GlynnCorrespondence.BranchN n c (u k) (u (k + 1))) ∧
      ∀ k, ‖u k‖ ≤ rho}
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {u : ℕ → ℂ |
        ∀ k, GlynnCorrespondence.BranchN n c (u k) (u (k + 1))} := by
      rw [show {u : ℕ → ℂ |
            ∀ k, GlynnCorrespondence.BranchN n c (u k) (u (k + 1))} =
          ⋂ k, {u : ℕ → ℂ | GlynnCorrespondence.BranchN n c (u k) (u (k + 1))} by
        ext u; simp]
      apply isClosed_iInter
      intro k
      have hcont : Continuous (fun u : ℕ → ℂ =>
          (u (k + 1) - c) ^ (2 * n) - (u k) ^ (3 * n)) := by fun_prop
      have hset : {u : ℕ → ℂ | GlynnCorrespondence.BranchN n c (u k) (u (k + 1))} =
          (fun u : ℕ → ℂ =>
            (u (k + 1) - c) ^ (2 * n) - (u k) ^ (3 * n)) ⁻¹' {0} := by
        ext u; simp [GlynnCorrespondence.BranchN, sub_eq_zero]
      rw [hset]
      exact isClosed_singleton.preimage hcont
    have h2 : IsClosed {u : ℕ → ℂ | ∀ k, ‖u k‖ ≤ rho} := by
      rw [show {u : ℕ → ℂ | ∀ k, ‖u k‖ ≤ rho} =
          ⋂ k, {u : ℕ → ℂ | ‖u k‖ ≤ rho} by ext u; simp]
      apply isClosed_iInter
      intro k
      exact isClosed_le (by fun_prop) continuous_const
    rw [show S = {u : ℕ → ℂ |
          ∀ k, GlynnCorrespondence.BranchN n c (u k) (u (k + 1))} ∩
        {u : ℕ → ℂ | ∀ k, ‖u k‖ ≤ rho} by ext u; simp [S]]
    exact h1.inter h2
  have hScompact : IsCompact S := by
    have hpi : IsCompact
        (Set.univ.pi (fun _ : ℕ => Metric.closedBall (0 : ℂ) rho)) :=
      isCompact_univ_pi (fun _ => isCompact_closedBall (0 : ℂ) rho)
    refine IsCompact.of_isClosed_subset
      (s := Set.univ.pi (fun _ : ℕ => Metric.closedBall (0 : ℂ) rho))
      (t := S) hpi hSclosed ?_
    intro u hu
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_eq_norm,
      true_implies]
    intro k
    simpa using hu.2 k
  have himage : (fun u : ℕ → ℂ => u 0) '' S = GlynnCorrespondence.K n c := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, rfl, hu.1, ⟨rho, hu.2⟩⟩
    · rintro ⟨u, h0, hb, R, hR⟩
      have hbounded : ∀ k, ‖u k‖ ≤ rho := by
        intro k
        by_contra hk
        have hkgt : rho < ‖u k‖ := lt_of_not_ge hk
        have htail : u k ∈ GlynnCorrespondence.K n c := by
          refine ⟨fun j => u (k + j), ?_, ?_, R, ?_⟩
          · simp
          · intro j
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb (k + j)
          · intro j
            exact hR (k + j)
        exact K_escape n hn c (u k) rho hrho hroot hkgt htail
      exact ⟨u, ⟨hb, hbounded⟩, h0⟩
  rw [← himage]
  exact hScompact.image (continuous_apply 0)

#print axioms GlynnEscape.branchN_lower
#print axioms GlynnEscape.branch_lower
#print axioms GlynnEscape.K_escape

#print axioms GlynnEscape.strictMono_f
#print axioms GlynnEscape.one_step_lower
#print axioms GlynnEscape.escape_growth
#print axioms GlynnEscape.log_escape
#print axioms GlynnEscape.exists_escape_radius
#print axioms GlynnEscape.K_compact

end GlynnEscape
