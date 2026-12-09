import Mathlib

/-!
# The correspondences `(w - c)^(2n) = z^(3n)`

For `n ≥ 1` the algebraic correspondence with exponent `3n/2n` has `2n`
branches. This file formalizes the two structural facts:

* `branchN_of_dvd` — if `n ∣ m`, every `n`-branch is an `m`-branch;
* `K_mono` — hence the filled sets are monotone along divisibility.

It also shows that any principal branch of the `n = 1` correspondence
(`(g z - c)^2 = z^3`) is a branch for every `n`, so the principal-root set is
contained in `K n c` for all `n`.

Not formalized here: nonemptiness of `K n c` for every `c` (a nested-compact
argument) and positive area at `c = -0.2` (the attracting-disk argument).
-/

namespace GlynnCorrespondence

/-- The `n`-th correspondence: `(w - c)^(2n) = z^(3n)`. -/
def BranchN (n : ℕ) (c z w : ℂ) : Prop := (w - c) ^ (2 * n) = z ^ (3 * n)

/-- Points with at least one bounded forward orbit of the `n`-th correspondence. -/
def K (n : ℕ) (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = z ∧ (∀ k, BranchN n c (u k) (u (k + 1))) ∧
    ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R}

/-- Bounded-orbit set of a single-valued principal branch `g`. -/
def G (g : ℂ → ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k, ‖g^[k] z‖ ≤ R}

/-- Branch monotonicity: if `n ∣ m`, every `n`-branch is an `m`-branch. -/
theorem branchN_of_dvd {n m : ℕ} (h : n ∣ m) {c z w : ℂ}
    (hb : BranchN n c z w) : BranchN m c z w := by
  obtain ⟨k, rfl⟩ := h
  unfold BranchN at hb ⊢
  have h2 : 2 * (n * k) = (2 * n) * k := by ring
  have h3 : 3 * (n * k) = (3 * n) * k := by ring
  rw [h2, h3, pow_mul (w - c) (2 * n) k, pow_mul z (3 * n) k, hb]

/-- Filled sets are monotone along divisibility. -/
theorem K_mono {n m : ℕ} (h : n ∣ m) (c : ℂ) : K n c ⊆ K m c := by
  rintro z ⟨u, h0, hb, R, hR⟩
  exact ⟨u, h0, fun k => branchN_of_dvd h (hb k), R, hR⟩

/-- A principal branch of the `(3,2)` correspondence is a branch for every `n`. -/
theorem branchN_of_principal (g : ℂ → ℂ) (c : ℂ)
    (hg : ∀ z, (g z - c) ^ 2 = z ^ 3) (n : ℕ) (z : ℂ) :
    BranchN n c z (g z) := by
  unfold BranchN
  rw [show 2 * n = 2 * n by rfl, pow_mul, pow_mul, hg z]

/-- The principal-root set is contained in the `n`-th filled set. -/
theorem G_subset_K (g : ℂ → ℂ) (c : ℂ)
    (hg : ∀ z, (g z - c) ^ 2 = z ^ 3) (n : ℕ) : G g ⊆ K n c := by
  rintro z ⟨R, hR⟩
  refine ⟨fun k => g^[k] z, rfl, ?_, R, fun k => hR k⟩
  intro k
  change BranchN n c (g^[k] z) (g^[k + 1] z)
  have hstep : g^[k + 1] z = g (g^[k] z) := Function.iterate_succ_apply' g k z
  rw [hstep]
  exact branchN_of_principal g c hg n (g^[k] z)

/-- Nonemptiness transfers from the principal set to every filled set. -/
theorem K_nonempty_of_G_nonempty (g : ℂ → ℂ) (c : ℂ)
    (hg : ∀ z, (g z - c) ^ 2 = z ^ 3) (n : ℕ) (hG : (G g).Nonempty) :
    (K n c).Nonempty :=
  hG.mono (G_subset_K g c hg n)

#print axioms GlynnCorrespondence.branchN_of_principal
#print axioms GlynnCorrespondence.branchN_of_dvd
#print axioms GlynnCorrespondence.K_mono
#print axioms GlynnCorrespondence.G_subset_K
#print axioms GlynnCorrespondence.K_nonempty_of_G_nonempty

open Polynomial in
/-- Every correspondence `(w-c)^(2n) = z^(3n)` has a fixed point: the equation
`(z-c)^(2n) = z^(3n)` is a polynomial of degree `3n`, so it has a root. -/
theorem exists_fixed (n : ℕ) (hn : 0 < n) (c : ℂ) :
    ∃ z : ℂ, BranchN n c z z := by
  let P : ℂ[X] := (X - C c) ^ (2 * n) - X ^ (3 * n)
  have h1 : degree ((X - C c) ^ (2 * n) : ℂ[X]) = (2 * n : ℕ) := by
    rw [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
  have h2 : degree (X ^ (3 * n) : ℂ[X]) = (3 * n : ℕ) := degree_X_pow ..
  have hlt : degree ((X - C c) ^ (2 * n) : ℂ[X]) < degree (X ^ (3 * n) : ℂ[X]) := by
    rw [h1, h2]
    exact_mod_cast (by omega : 2 * n < 3 * n)
  have hdeg : degree P = (3 * n : ℕ) := by
    unfold P
    rw [degree_sub_eq_right_of_degree_lt hlt, h2]
  have hpos : 0 < degree P := by
    rw [hdeg]
    exact_mod_cast (by omega : 0 < 3 * n)
  obtain ⟨z, hz⟩ := Complex.exists_root hpos
  refine ⟨z, ?_⟩
  unfold BranchN
  have hz' : (z - c) ^ (2 * n) - z ^ (3 * n) = 0 := by
    simpa [P] using hz
  exact sub_eq_zero.mp hz'

/-- The `n`-th filled set is nonempty for every parameter. -/
theorem K_nonempty (n : ℕ) (hn : 0 < n) (c : ℂ) : (K n c).Nonempty := by
  obtain ⟨z, hz⟩ := exists_fixed n hn c
  exact ⟨z, fun _ => z, rfl, fun _ => hz, ‖z‖, fun _ => le_rfl⟩

#print axioms GlynnCorrespondence.exists_fixed
#print axioms GlynnCorrespondence.K_nonempty

/-- If a ball around `z0` is mapped into itself by a branch of the `n`-th
correspondence with contraction factor `q < 1`, then the whole ball lies in
`K n c`. The numeric instance at `c = -0.2` is certified outside Lean in
`certify_area.py` (Arb balls): `q = 0.643019...`, `r = 0.01`, bound
`0.006430 < 0.01`. This theorem takes that instance as a hypothesis. -/
theorem ball_subset_K_of_contracting
    (n : ℕ) (c z0 : ℂ) (r q : ℝ) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ z, ‖z - z0‖ ≤ r →
      ∃ w, BranchN n c z w ∧ ‖w - z0‖ ≤ q * ‖z - z0‖) :
    ∀ z, ‖z - z0‖ ≤ r → z ∈ K n c := by
  intro z hz
  let f : {w : ℂ // ‖w - z0‖ ≤ r} → {w : ℂ // ‖w - z0‖ ≤ r} := fun w =>
    ⟨Classical.choose (hstep w.1 w.2), by
      have h := (Classical.choose_spec (hstep w.1 w.2)).2
      have hw : ‖w.1 - z0‖ ≤ r := w.2
      have hmul : q * ‖w.1 - z0‖ ≤ q * r := mul_le_mul_of_nonneg_left hw hq0
      have hqr : q * r < r := by nlinarith
      linarith⟩
  let u : ℕ → {w : ℂ // ‖w - z0‖ ≤ r} := fun k =>
    Nat.rec ⟨z, hz⟩ (fun _ wk => f wk) k
  refine ⟨fun k => (u k).1, rfl, ?_, ‖z0‖ + r, ?_⟩
  · intro k
    exact (Classical.choose_spec (hstep (u k).1 (u k).2)).1
  · intro k
    have hk : ‖(u k).1 - z0‖ ≤ r := (u k).2
    have hsplit : (u k).1 = ((u k).1 - z0) + z0 := by ring
    calc ‖(u k).1‖ = ‖((u k).1 - z0) + z0‖ := congrArg norm hsplit
      _ ≤ ‖(u k).1 - z0‖ + ‖z0‖ := norm_add_le _ _
      _ ≤ r + ‖z0‖ := by linarith
      _ = ‖z0‖ + r := by ring

/-- The same, stated as: the ball is contained in `K n c`, hence `K n c` has
nonempty interior. -/
theorem ball_subset_K_of_contracting' (n : ℕ) (c z0 : ℂ) (r q : ℝ)
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ z, ‖z - z0‖ ≤ r →
      ∃ w, BranchN n c z w ∧ ‖w - z0‖ ≤ q * ‖z - z0‖) :
    Metric.closedBall z0 r ⊆ K n c :=
  fun x hx => ball_subset_K_of_contracting n c z0 r q hr hq0 hq1 hstep x (by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx)

#print axioms GlynnCorrespondence.ball_subset_K_of_contracting
#print axioms GlynnCorrespondence.ball_subset_K_of_contracting'

open Polynomial in
/-- For every `p > q ≥ 1` the correspondence `(w-c)^q = z^p` has a fixed point,
so its filled set is nonempty for every parameter. -/
theorem exists_fixed_pq (p q : ℕ) (_hq : 0 < q) (hpq : q < p) (c : ℂ) :
    ∃ z : ℂ, (z - c) ^ q = z ^ p := by
  let P : ℂ[X] := X ^ p - (X - C c) ^ q
  have h1 : degree (X ^ p : ℂ[X]) = (p : ℕ) := degree_X_pow ..
  have h2 : degree ((X - C c) ^ q : ℂ[X]) = (q : ℕ) := by
    rw [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
  have hlt : degree ((X - C c) ^ q : ℂ[X]) < degree (X ^ p : ℂ[X]) := by
    rw [h1, h2]
    exact_mod_cast hpq
  have hdeg : degree P = (p : ℕ) := by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt hlt, h1]
  have hpos : 0 < degree P := by
    rw [hdeg]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le q) hpq)
  obtain ⟨z, hz⟩ := Complex.exists_root hpos
  refine ⟨z, ?_⟩
  have hz' : z ^ p - (z - c) ^ q = 0 := by
    simpa [P] using hz
  exact (sub_eq_zero.mp hz').symm

/-- Nonemptiness of the filled set for the general `(p,q)` correspondence. -/
theorem K_nonempty_pq (p q : ℕ) (hq : 0 < q) (hpq : q < p) (c : ℂ) :
    ∃ z : ℂ, ∃ u : ℕ → ℂ, u 0 = z ∧
      (∀ k, (u (k + 1) - c) ^ q = (u k) ^ p) ∧ ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R := by
  obtain ⟨z, hz⟩ := exists_fixed_pq p q hq hpq c
  exact ⟨z, fun _ => z, rfl, fun _ => hz, ‖z‖, fun _ => le_rfl⟩

#print axioms GlynnCorrespondence.exists_fixed_pq
#print axioms GlynnCorrespondence.K_nonempty_pq

end GlynnCorrespondence
