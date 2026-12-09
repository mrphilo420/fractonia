import Mathlib
import Core.GlynnCorrespondence
import Core.GlynnLog
/-!
# The central disk lemma

Every branch of the `(3,2)` correspondence satisfies
`‖w‖ ≤ ‖c‖ + ‖z‖^(3/2)`. Hence if `r - r^(3/2) ≥ ‖c‖`, the closed disk
`D̄(0,r)` is invariant, and it is contained in `G_c`, `G^Log_c` and `K_c`.
-/

namespace GlynnDisks

open Polynomial

open Complex

/-- `x^(3/2) = sqrt (x^3)` for `x ≥ 0`. -/
theorem rpow_three_halves_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt (x ^ 3) := by
  rw [show (3 : ℝ) / 2 = 3 * (1 / 2) by ring, Real.rpow_mul hx]
  rw [← Real.sqrt_eq_rpow]
  simp

/-- Every branch of the correspondence satisfies the norm bound. -/
theorem branch_norm_le (c z w : ℂ) (h : (w - c) ^ 2 = z ^ 3) :
    ‖w‖ ≤ ‖c‖ + Real.sqrt (‖z‖ ^ 3) := by
  have hsq : ‖w - c‖ ^ 2 = ‖z‖ ^ 3 := by
    rw [← norm_pow, h, norm_pow]
  have hnorm : ‖w - c‖ = Real.sqrt (‖z‖ ^ 3) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)]
    exact hsq.symm
  calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
    _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
    _ = ‖c‖ + Real.sqrt (‖z‖ ^ 3) := by rw [hnorm]; ring

/-- The log branch satisfies the same bound. -/
theorem log_branch_norm_le (c z : ℂ) :
    ‖GlynnLog.gLog c z‖ ≤ ‖c‖ + Real.sqrt (‖z‖ ^ 3) := by
  have hz : ‖z ^ ((3 : ℂ) / 2)‖ = ‖z‖ ^ ((3 : ℝ) / 2) := by
    simpa using Complex.norm_cpow_real z ((3 : ℝ) / 2)
  calc ‖GlynnLog.gLog c z‖ = ‖c + z ^ ((3 : ℂ) / 2)‖ := rfl
    _ ≤ ‖c‖ + ‖z ^ ((3 : ℂ) / 2)‖ := norm_add_le _ _
    _ = ‖c‖ + ‖z‖ ^ ((3 : ℝ) / 2) := by rw [hz]
    _ = ‖c‖ + Real.sqrt (‖z‖ ^ 3) := by
        rw [rpow_three_halves_eq_sqrt (norm_nonneg z)]

#print axioms GlynnDisks.rpow_three_halves_eq_sqrt
#print axioms GlynnDisks.branch_norm_le
#print axioms GlynnDisks.log_branch_norm_le

/-- If `r - r^(3/2) ≥ ‖c‖`, the log branch maps the disk into itself. -/
theorem log_disk_invariant (c : ℂ) (r : ℝ) (_hr : 0 ≤ r)
    (hc : ‖c‖ + Real.sqrt (r ^ 3) ≤ r) :
    ∀ z, ‖z‖ ≤ r → ‖GlynnLog.gLog c z‖ ≤ r := by
  intro z hz
  have h1 := GlynnDisks.log_branch_norm_le c z
  have h2 : Real.sqrt (‖z‖ ^ 3) ≤ Real.sqrt (r ^ 3) := by
    apply Real.sqrt_le_sqrt
    exact pow_le_pow_left₀ (norm_nonneg z) hz 3
  linarith

/-- The disk is contained in the log-branch set `G_c`. -/
theorem disk_subset_GLog (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hc : ‖c‖ + Real.sqrt (r ^ 3) ≤ r) :
    Metric.closedBall 0 r ⊆ GlynnLog.GLog c := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  refine ⟨r, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz'
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact log_disk_invariant c r hr hc _ ih

/-- The disk is contained in `K_c` for every `n`. -/
theorem disk_subset_K (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hc : ‖c‖ + Real.sqrt (r ^ 3) ≤ r) (n : ℕ) :
    Metric.closedBall 0 r ⊆ GlynnCorrespondence.K n c :=
  (disk_subset_GLog c r hr hc).trans (GlynnLog.GLog_subset_K c n)

/-- At the endpoint `‖c‖ = 4/27`, the value `r = 4/9` satisfies the
invariance inequality with equality: `4/9 - (4/9)^(3/2) = 4/27`. -/
theorem endpoint_radius :
    (4 / 9 : ℝ) - Real.sqrt ((4 / 9 : ℝ) ^ 3) = 4 / 27 := by
  norm_num [Real.sqrt_eq_iff_eq_sq]

#print axioms GlynnDisks.log_disk_invariant
#print axioms GlynnDisks.disk_subset_GLog
#print axioms GlynnDisks.disk_subset_K
#print axioms GlynnDisks.endpoint_radius

/-- Every fixed point of the log branch satisfies the cubic
`z^3 - z^2 + 2 c z - c^2 = 0`. -/
theorem fixed_point_cubic (c z : ℂ) (h : z = GlynnLog.gLog c z) :
    z ^ 3 - z ^ 2 + 2 * c * z - c ^ 2 = 0 := by
  have hzc : z - c = z ^ ((3 : ℂ) / 2) := by
    calc z - c = GlynnLog.gLog c z - c := by conv_lhs => rw [h]
      _ = z ^ ((3 : ℂ) / 2) := by unfold GlynnLog.gLog; ring
  have hspec : (z ^ ((3 : ℂ) / 2)) ^ 2 = z ^ 3 := by
    have h := GlynnLog.log_branch_spec c z
    unfold GlynnLog.gLog at h
    rw [add_sub_cancel_left] at h
    exact h
  have hsq : (z - c) ^ 2 = z ^ 3 := by
    rw [hzc]
    exact hspec
  linear_combination -hsq

/-- At `c = 4/27` the fixed-point cubic `z^3 - z^2 + (8/27) z - 16/729` factors
as `(z - 4/9)^2 (z - 1/9)`, so `z = 4/9` is a double (parabolic) root and
`z = 1/9` is the third root --- a fixed point of the minus branch, not of the
principal branch. -/
theorem cubic_parabolic (z : ℂ) :
    z ^ 3 - z ^ 2 + (8 / 27 : ℂ) * z - (16 / 729 : ℂ) =
      (z - (4 / 9 : ℂ)) ^ 2 * (z - (1 / 9 : ℂ)) := by
  ring

/-- The derivative of the fixed-point cubic vanishes at `z = 4/9` when
`c = 4/27`, confirming the double (parabolic) root. -/
theorem cubic_parabolic_deriv :
    3 * (4 / 9 : ℂ) ^ 2 - 2 * (4 / 9 : ℂ) + 2 * (4 / 27 : ℂ) = 0 := by
  norm_num

#print axioms GlynnDisks.fixed_point_cubic
#print axioms GlynnDisks.cubic_parabolic

/-- The discriminant of the fixed-point cubic
`z^3 - z^2 + 2 c z - c^2` is `c^3 (4 - 27 c)`. -/
theorem cubic_discriminant (c : ℂ) :
    (Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).discr =
      c ^ 3 * (4 - 27 * c) := by
  simp [Cubic.discr]
  ring

/-- For `c ≠ 0` and `c ≠ 4/27` the fixed-point cubic has three distinct
roots. -/
theorem cubic_roots_nodup (c : ℂ) (hc0 : c ≠ 0) (hc : c ≠ 4 / 27) :
    ((Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).toPoly).roots.Nodup := by
  have hdisc : (Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).discr ≠ 0 := by
    rw [show (Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).discr =
        c ^ 3 * (4 - 27 * c) by
      simp [Cubic.discr]
      ring]
    refine mul_ne_zero (pow_ne_zero 3 hc0) ?_
    intro h4
    apply hc
    have h : (27 : ℂ) * c = 4 := by
      linear_combination -h4
    field_simp [show (27 : ℂ) ≠ 0 by norm_num]
    linear_combination h
  have ha : (1 : ℂ) ≠ 0 := by norm_num
  have hsplit : ((Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).toPoly).Splits :=
    IsAlgClosed.splits _
  have hsplit' :
      ((Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2))).toPoly.map
        (RingHom.id ℂ)).Splits := by
    simpa using hsplit
  have h := (Cubic.discr_ne_zero_iff_roots_nodup
    (P := Cubic.mk (1 : ℂ) (-1) (2 * c) (-(c ^ 2)))
    (φ := RingHom.id ℂ) ha hsplit').mp hdisc
  rwa [Cubic.map_roots, Polynomial.map_id] at h

/-- At `c = 0` the fixed-point cubic factors as `z^2 (z - 1)`. -/
theorem cubic_zero_factor (z : ℂ) :
    z ^ 3 - z ^ 2 + (0 : ℂ) * z - (0 : ℂ) = z ^ 2 * (z - 1) := by
  ring

#print axioms GlynnDisks.cubic_parabolic_deriv
#print axioms GlynnDisks.cubic_discriminant
#print axioms GlynnDisks.cubic_roots_nodup
#print axioms GlynnDisks.cubic_zero_factor

/-- For any branch map `g` of the correspondence, the disk is contained in its
bounded-orbit set. This covers the cube-then-root branch without naming it. -/
theorem disk_subset_branch_G (g : ℂ → ℂ) (c : ℂ) (r : ℝ) (_hr : 0 ≤ r)
    (hg : ∀ z, (g z - c) ^ 2 = z ^ 3)
    (hc : ‖c‖ + Real.sqrt (r ^ 3) ≤ r) :
    Metric.closedBall 0 r ⊆ {z | ∃ R : ℝ, ∀ k, ‖g^[k] z‖ ≤ R} := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hstep : ∀ w, ‖w‖ ≤ r → ‖g w‖ ≤ r := by
    intro w hw
    have h1 := branch_norm_le c w (g w) (hg w)
    have h2 : Real.sqrt (‖w‖ ^ 3) ≤ Real.sqrt (r ^ 3) := by
      apply Real.sqrt_le_sqrt
      exact pow_le_pow_left₀ (norm_nonneg w) hw 3
    linarith
  refine ⟨r, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz'
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih

#print axioms GlynnDisks.disk_subset_branch_G

/-! ## The general `(p,q)` disk lemma

For `(w - c)^q = z^p` with `p > q ≥ 1` the same estimate holds with exponent
`P = p/q`: `‖w‖ ≤ ‖c‖ + ‖z‖^P`. The disk `D̄(0,r)` is forward-invariant when
`‖c‖ + r^P ≤ r`, and `r ↦ r - r^P` is maximized at `r = P^{-1/(P-1)}`, whose
value is `c_P = r - r^P`; for `P = 3/2` this recovers `r = 4/9`, `c_P = 4/27`. -/

/-- The filled set of the general `(p,q)` correspondence. -/
def Kpq (p q : ℕ) (c : ℂ) : Set ℂ :=
  {z | ∃ u : ℕ → ℂ, u 0 = z ∧ (∀ k, (u (k + 1) - c) ^ q = (u k) ^ p) ∧
    ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R}

/-- Every `z` has a `(p,q)`-branch: `X^q - z^p` has a root, so some `w` has
`(w - c)^q = z^p`. -/
theorem branch_exists_pq (p q : ℕ) (hq : 0 < q) (c z : ℂ) :
    ∃ w : ℂ, (w - c) ^ q = z ^ p := by
  let P : ℂ[X] := X ^ q - C (z ^ p)
  have hdeg : degree P = (q : ℕ) := by
    unfold P
    exact degree_X_pow_sub_C hq (z ^ p)
  have hpos : 0 < degree P := by rw [hdeg]; exact_mod_cast hq
  obtain ⟨t, ht⟩ := Complex.exists_root hpos
  refine ⟨c + t, ?_⟩
  have ht' : t ^ q - z ^ p = 0 := by simpa [P] using ht
  rw [add_sub_cancel_left]
  exact sub_eq_zero.mp ht'

/-- From `(w - c)^q = z^p` with `q > 0`: `‖w - c‖ = ‖z‖^(p/q)`. -/
theorem branch_norm_sub_pq (p q : ℕ) (hq : 0 < q) (c z w : ℂ)
    (h : (w - c) ^ q = z ^ p) :
    ‖w - c‖ = ‖z‖ ^ ((p : ℝ) / (q : ℝ)) := by
  have hx : 0 ≤ ‖w - c‖ := norm_nonneg _
  have hy : 0 ≤ ‖z‖ := norm_nonneg _
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hq1 : (q : ℝ) * (1 / (q : ℝ)) = 1 := mul_one_div_cancel hq0
  have hpow : ‖w - c‖ ^ q = ‖z‖ ^ p := by
    rw [← norm_pow, h, norm_pow]
  calc
    ‖w - c‖ = ‖w - c‖ ^ ((q : ℝ) * (1 / (q : ℝ))) := by
        rw [hq1]
        simp [Real.rpow_one]
    _ = (‖w - c‖ ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by rw [Real.rpow_mul hx]
    _ = (‖w - c‖ ^ q) ^ (1 / (q : ℝ)) := by rw [Real.rpow_natCast]
    _ = (‖z‖ ^ p) ^ (1 / (q : ℝ)) := by rw [hpow]
    _ = (‖z‖ ^ (p : ℝ)) ^ (1 / (q : ℝ)) := by rw [← Real.rpow_natCast]
    _ = ‖z‖ ^ ((p : ℝ) * (1 / (q : ℝ))) := by rw [← Real.rpow_mul hy]
    _ = ‖z‖ ^ ((p : ℝ) / (q : ℝ)) := by
        congr 1
        ring

/-- The general norm bound: `‖w‖ ≤ ‖c‖ + ‖z‖^(p/q)`. -/
theorem branch_norm_le_pq (p q : ℕ) (hq : 0 < q) (c z w : ℂ)
    (h : (w - c) ^ q = z ^ p) :
    ‖w‖ ≤ ‖c‖ + ‖z‖ ^ ((p : ℝ) / (q : ℝ)) := by
  have hsub := branch_norm_sub_pq p q hq c z w h
  calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
    _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
    _ = ‖z‖ ^ ((p : ℝ) / (q : ℝ)) + ‖c‖ := by rw [hsub]
    _ = ‖c‖ + ‖z‖ ^ ((p : ℝ) / (q : ℝ)) := by ring

/-- **Disk invariance for `(p,q)`.** If `‖c‖ + r^(p/q) ≤ r` and `‖z‖ ≤ r`, then
every branch point `w` of `z` stays in the disk. -/
theorem branch_maps_disk_pq (p q : ℕ) (hq : 0 < q) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hc : ‖c‖ + r ^ ((p : ℝ) / (q : ℝ)) ≤ r) :
    ∀ ⦃z w : ℂ⦄, ‖z‖ ≤ r → (w - c) ^ q = z ^ p → ‖w‖ ≤ r := by
  intro z w hz hw
  have h1 := branch_norm_le_pq p q hq c z w hw
  have hpq : 0 ≤ (p : ℝ) / (q : ℝ) := by
    exact div_nonneg (by positivity) (by exact_mod_cast (le_of_lt hq))
  have h2 : ‖z‖ ^ ((p : ℝ) / (q : ℝ)) ≤ r ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow (norm_nonneg z) hz hpq
  linarith

/-- The invariant disk is contained in the filled set `Kpq` for `(p,q)`. -/
theorem disk_subset_Kpq (p q : ℕ) (hq : 0 < q) (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hc : ‖c‖ + r ^ ((p : ℝ) / (q : ℝ)) ≤ r) :
    Metric.closedBall 0 r ⊆ Kpq p q c := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let u : ℕ → ℂ := fun k =>
    Nat.rec z (fun _ prev => Classical.choose (branch_exists_pq p q hq c prev)) k
  refine ⟨u, rfl, ?_, r, ?_⟩
  · intro k
    simpa [u] using (Classical.choose_spec (branch_exists_pq p q hq c (u k)))
  · intro k
    induction k with
    | zero => simpa [u] using hz'
    | succ k ih =>
        have hw : (u (k + 1) - c) ^ q = (u k) ^ p := by
          simpa [u] using (Classical.choose_spec (branch_exists_pq p q hq c (u k)))
        exact branch_maps_disk_pq p q hq c r hr hc ih hw

/-! ## The principal `(p,q)` cube-then-root map (the app's convention)

The Fractonia app renders `z ↦ c + (z^p)^(1/q)` with the principal `q`-th root,
which for `(p,q) = (3,2)` is `c + sqrt(z^3)`. This is **not** the log branch
`c + z^(p/q)`: the two differ by a `q`-th root of unity, and the Misiurewicz
orbit is an orbit of the former. The map is `p`-fold symmetric: `ζ^p = 1`
implies `g(ζ z) = g(z)`.
-/

/-- The principal `(p,q)` cube-then-root branch `z ↦ c + (z^p)^(1/q)`. -/
noncomputable def glynnMapPq (p q : ℕ) (c z : ℂ) : ℂ := c + (z ^ p) ^ ((1 : ℂ) / q)

/-- The filled set of the principal `(p,q)` branch: points with bounded forward
orbits under `glynnMapPq`. -/
noncomputable def GPq (p q : ℕ) (c : ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k, ‖(glynnMapPq p q c)^[k] z‖ ≤ R}

/-- The map is a branch of the `(p,q)` correspondence: `(g z - c)^q = z^p`. -/
theorem glynnMapPq_spec (p q : ℕ) (hq : 0 < q) (c z : ℂ) :
    (glynnMapPq p q c z - c) ^ q = z ^ p := by
  unfold glynnMapPq
  rw [add_sub_cancel_left]
  have h := Complex.cpow_nat_mul (z ^ p) q ((1 : ℂ) / q)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have h2 : (q : ℂ) * ((1 : ℂ) / q) = 1 := mul_one_div_cancel hq0
  rw [h2, Complex.cpow_one] at h
  exact h.symm

/-- `p`-fold invariance of the map: for `ζ^p = 1`, `g(ζ z) = g(z)`. -/
theorem glynnMapPq_rotate {p q : ℕ} {ζ : ℂ} (hζ : ζ ^ p = 1) (c z : ℂ) :
    glynnMapPq p q c (ζ * z) = glynnMapPq p q c z := by
  unfold glynnMapPq
  rw [mul_pow, hζ, one_mul]

/-- The filled set is completely invariant under the map. -/
theorem GPq_completely_invariant {p q : ℕ} (c z : ℂ) :
    z ∈ GPq p q c ↔ glynnMapPq p q c z ∈ GPq p q c := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, ?_⟩
    intro k
    have h : (glynnMapPq p q c)^[k] (glynnMapPq p q c z) = (glynnMapPq p q c)^[k + 1] z :=
      (Function.iterate_succ_apply (f := glynnMapPq p q c) k z).symm
    rw [h]
    exact hR (k + 1)
  · rintro ⟨R, hR⟩
    refine ⟨max ‖z‖ R, ?_⟩
    intro k
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
        rw [Function.iterate_succ_apply (f := glynnMapPq p q c)]
        exact le_trans (hR k) (le_max_right _ _)

/-- **`p`-fold rotational invariance of the principal `(p,q)` filled set.** For
any `ζ` with `ζ^p = 1`, `ζ z ∈ G_{p,q} ↔ z ∈ G_{p,q}`. The `(3,2)` case is the
cube root `ω`; the app's `(7,5)` case is a 7-fold symmetry. -/
theorem GPq_rotate {p q : ℕ} {ζ : ℂ} (hζ : ζ ^ p = 1) (c z : ℂ) :
    ζ * z ∈ GPq p q c ↔ z ∈ GPq p q c := by
  rw [GPq_completely_invariant, glynnMapPq_rotate hζ, ← GPq_completely_invariant]

/-- **An invariant ball is in the filled set.** If `g` maps the closed ball
`D(z0,r)` into itself, then the ball is contained in `GPq`. This is the step
that turns an attracting fixed point plus a contraction estimate into positive
area; the estimate itself is a numerical certificate. -/
theorem GPq_contains_ball {p q : ℕ} (c z0 : ℂ) (r : ℝ)
    (hmaps : ∀ z, ‖z - z0‖ ≤ r → ‖glynnMapPq p q c z - z0‖ ≤ r) :
    Metric.closedBall z0 r ⊆ GPq p q c := by
  intro z hz
  have hz0 : ‖z - z0‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  refine ⟨‖z0‖ + r, ?_⟩
  have hstay : ∀ k, ‖(glynnMapPq p q c)^[k] z - z0‖ ≤ r := by
    intro k
    induction k with
    | zero => simpa using hz0
    | succ k ih =>
        rw [Function.iterate_succ_apply' (f := glynnMapPq p q c)]
        exact hmaps _ ih
  intro k
  calc ‖(glynnMapPq p q c)^[k] z‖ = ‖((glynnMapPq p q c)^[k] z - z0) + z0‖ := by ring_nf
    _ ≤ ‖(glynnMapPq p q c)^[k] z - z0‖ + ‖z0‖ := norm_add_le _ _
    _ ≤ r + ‖z0‖ := by linarith [hstay k]
    _ = ‖z0‖ + r := by ring

/-- **Invariant ball from a derivative bound (mean value inequality).** If `f`
fixes `z0`, is complex-differentiable on the ball, and `‖f'‖ ≤ C` there with
`C ≤ 1`, then `f` maps the ball into itself. This is the analytic step that lets
a numerical derivative bound certify an invariant disk. -/
theorem mapsTo_ball_of_norm_deriv_le
    {f : ℂ → ℂ} {z0 : ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (hfix : f z0 = z0)
    (hdiff : ∀ z ∈ Metric.closedBall z0 r, DifferentiableAt ℂ f z)
    (hbound : ∀ z ∈ Metric.closedBall z0 r, ‖deriv f z‖ ≤ C)
    (hC : C ≤ 1) :
    ∀ z, ‖z - z0‖ ≤ r → ‖f z - z0‖ ≤ r := by
  intro z hz
  have hz' : z ∈ Metric.closedBall z0 r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have h0 : z0 ∈ Metric.closedBall z0 r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hr
  have h := (convex_closedBall z0 r).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) hdiff hbound h0 hz'
  rw [hfix] at h
  calc ‖f z - z0‖ ≤ C * ‖z - z0‖ := h
    _ ≤ 1 * r := mul_le_mul hC hz (norm_nonneg _) (by norm_num)
    _ = r := by ring

/-- **Certificate interface for positive area at `(p,q)`.** If `z0` is a fixed
point of `g`, `g` is holomorphic on `D(z0,r)`, and `‖g'‖ ≤ C ≤ 1` there, then
`D(z0,r) ⊆ GPq`. A ball-arithmetic certificate supplies the four hypotheses;
for `(p,q) = (7,5)` at `c = -0.22+0.1i`, `certify_area_pq.py` gives
`r = 0.045`, `C ≈ 0.751`. -/
theorem GPq_ball_of_deriv_bound
    (p q : ℕ) (c z0 : ℂ) (r C : ℝ) (hr : 0 ≤ r)
    (hfix : glynnMapPq p q c z0 = z0)
    (hdiff : ∀ z ∈ Metric.closedBall z0 r, DifferentiableAt ℂ (glynnMapPq p q c) z)
    (hbound : ∀ z ∈ Metric.closedBall z0 r, ‖deriv (glynnMapPq p q c) z‖ ≤ C)
    (hC : C ≤ 1) :
    Metric.closedBall z0 r ⊆ GPq p q c :=
  GPq_contains_ball c z0 r (mapsTo_ball_of_norm_deriv_le hr hfix hdiff hbound hC)

#print axioms GlynnDisks.mapsTo_ball_of_norm_deriv_le
#print axioms GlynnDisks.GPq_ball_of_deriv_bound

/-- **Positive area from an invariant ball.** A nonempty invariant ball is a
nonempty open piece of `GPq`, so `GPq` has nonempty interior. -/
theorem GPq_interior_nonempty {p q : ℕ} (c z0 : ℂ) {r : ℝ} (hr : 0 < r)
    (hmaps : ∀ z, ‖z - z0‖ ≤ r → ‖glynnMapPq p q c z - z0‖ ≤ r) :
    ∃ z ∈ GPq p q c, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall z ρ ⊆ GPq p q c := by
  refine ⟨z0, GPq_contains_ball c z0 r hmaps ?_, r, hr, GPq_contains_ball c z0 r hmaps⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hr.le

#print axioms GlynnDisks.GPq_contains_ball
#print axioms GlynnDisks.GPq_interior_nonempty

#print axioms GlynnDisks.glynnMapPq_spec
#print axioms GlynnDisks.glynnMapPq_rotate
#print axioms GlynnDisks.GPq_completely_invariant
#print axioms GlynnDisks.GPq_rotate

/-- The critical radius `r = P^{-1/(P-1)}` where `r ↦ r - r^P` is maximized. -/
noncomputable def critRadius (P : ℝ) : ℝ := P ^ (-(1 / (P - 1)))
/-- The endpoint parameter bound `c_P = r - r^P` at the critical radius. -/
noncomputable def critParam (P : ℝ) : ℝ := critRadius P - critRadius P ^ P

/-- At `r = P^{-1/(P-1)}` the derivative of `r ↦ r - r^P` vanishes:
`r^(P-1) = 1/P`. (That this critical point is the maximizer is a one-variable
calculus fact, not formalized here.) -/
theorem critRadius_rpow_sub (P : ℝ) (hP0 : 0 < P) (hP1 : P ≠ 1) :
    (P ^ (-(1 / (P - 1)))) ^ (P - 1) = P⁻¹ := by
  calc
    (P ^ (-(1 / (P - 1)))) ^ (P - 1)
        = P ^ ((-(1 / (P - 1))) * (P - 1)) := by rw [← Real.rpow_mul hP0.le]
    _ = P ^ (-1 : ℝ) := by
        congr 1
        field_simp [sub_ne_zero.mpr hP1]
    _ = P⁻¹ := Real.rpow_neg_one P

/-- `P = 3/2`: the critical radius is `(3/2)^{-2} = 4/9`. -/
theorem critRadius_three_halves : critRadius (3 / 2 : ℝ) = 4 / 9 := by
  unfold critRadius
  norm_num [Real.rpow_neg, Real.rpow_intCast]

/-- `P = 3/2`: the endpoint parameter is `4/9 - (4/9)^(3/2) = 4/27`. -/
theorem critParam_three_halves : critParam (3 / 2 : ℝ) = 4 / 27 := by
  unfold critParam
  rw [critRadius_three_halves]
  rw [rpow_three_halves_eq_sqrt (by norm_num : 0 ≤ (4 / 9 : ℝ))]
  exact endpoint_radius


/-- The function `r ↦ r - r^P` is strictly increasing up to `critRadius P`
and strictly decreasing after it, so `critRadius P` is its global maximizer
on `[0, ∞)`. -/
theorem critParam_isMax (P : ℝ) (hP1 : 1 < P) :
    IsMaxOn (fun r : ℝ => r - r ^ P) (Set.Ici 0) (critRadius P) := by
  have hP0 : 0 < P := by linarith
  have hPne : P ≠ 1 := by linarith
  have hr0pos : 0 < critRadius P := by
    unfold critRadius
    exact Real.rpow_pos_of_pos hP0 _
  have hrpow : (critRadius P) ^ (P - 1) = P⁻¹ := by
    simpa [critRadius] using critRadius_rpow_sub P hP0 hPne
  have hderiv : ∀ r : ℝ,
      deriv (fun r : ℝ => r - r ^ P) r = 1 - P * r ^ (P - 1) := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r) 1 r := hasDerivAt_id r
    have h2 : HasDerivAt (fun r : ℝ => r ^ P) (P * r ^ (P - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inr hP1.le)
    exact (h1.sub h2).deriv
  have hmono : StrictMonoOn (fun r : ℝ => r - r ^ P)
      (Set.Icc 0 (critRadius P)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuous_id.sub
        (Real.continuous_rpow_const hP0.le)).continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      rw [hderiv]
      have hpow : r ^ (P - 1) < (critRadius P) ^ (P - 1) := by
        exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < P - 1))
          (Set.mem_Ici.mpr hr.1.le) (Set.mem_Ici.mpr hr0pos.le) hr.2
      rw [hrpow] at hpow
      have hlt : P * r ^ (P - 1) < 1 := by
        calc P * r ^ (P - 1) < P * P⁻¹ :=
              mul_lt_mul_of_pos_left hpow hP0
          _ = 1 := by field_simp
      linarith
  have hanti : StrictAntiOn (fun r : ℝ => r - r ^ P)
      (Set.Ici (critRadius P)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact (continuous_id.sub
        (Real.continuous_rpow_const hP0.le)).continuousOn
    · intro r hr
      rw [interior_Ici] at hr
      rw [hderiv]
      have hpow : (critRadius P) ^ (P - 1) < r ^ (P - 1) := by
        exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < P - 1))
          (Set.mem_Ici.mpr hr0pos.le)
          (Set.mem_Ici.mpr (le_trans hr0pos.le (Set.mem_Ioi.mp hr).le)) hr
      rw [hrpow] at hpow
      have hlt : 1 < P * r ^ (P - 1) := by
        calc (1 : ℝ) = P * P⁻¹ := by field_simp
          _ < P * r ^ (P - 1) := mul_lt_mul_of_pos_left hpow hP0
      linarith
  intro r hr
  by_cases h : r ≤ critRadius P
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact (hmono (Set.mem_Icc.mpr ⟨hr, h⟩)
        (Set.mem_Icc.mpr ⟨hr0pos.le, le_rfl⟩) hlt).le
    · rw [heq]
      simp
  · have h' : critRadius P < r := not_le.mp h
    exact (hanti (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr h'.le) h').le

/-- The sharp endpoint bound: for every `r ≥ 0`, `r - r^P ≤ critParam P`. -/
theorem critParam_max (P : ℝ) (hP1 : 1 < P) :
    ∀ r : ℝ, 0 ≤ r → r - r ^ P ≤ critParam P := by
  intro r hr
  have h := (isMaxOn_iff.mp (critParam_isMax P hP1)) r (Set.mem_Ici.mpr hr)
  simpa [critParam] using h

#print axioms GlynnDisks.branch_exists_pq
#print axioms GlynnDisks.branch_norm_sub_pq
#print axioms GlynnDisks.branch_norm_le_pq
#print axioms GlynnDisks.branch_maps_disk_pq
#print axioms GlynnDisks.disk_subset_Kpq
#print axioms GlynnDisks.critRadius_rpow_sub
#print axioms GlynnDisks.critRadius_three_halves
#print axioms GlynnDisks.critParam_three_halves
#print axioms GlynnDisks.critParam_isMax
#print axioms GlynnDisks.critParam_max

/-- **H4, dimension step.** For `|c| ≤ 4/27`, the principal `(3,2)` filled set
has nonempty interior (the invariant disk of radius `4/9`), hence Hausdorff
dimension `2`. The maximality of `c_P` is a separate parameter-space
question. -/
theorem dimH_GPq_three_halves_eq_two {c : ℂ} (hc : ‖c‖ ≤ 4 / 27) :
    dimH (GPq 3 2 c) = 2 := by
  have hr : (0 : ℝ) ≤ 4 / 9 := by norm_num
  have hroot : Real.sqrt ((4 / 9 : ℝ) ^ 3) = 8 / 27 := by
    rw [show (4 / 9 : ℝ) ^ 3 = (8 / 27) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc' : ‖c‖ + Real.sqrt ((4 / 9 : ℝ) ^ 3) ≤ 4 / 9 := by
    rw [hroot]
    linarith
  have hdisk : Metric.closedBall 0 (4 / 9) ⊆ GPq 3 2 c := by
    simpa [GPq] using
      (disk_subset_branch_G (glynnMapPq 3 2 c) c (4 / 9) hr
        (glynnMapPq_spec 3 2 (by norm_num) c) hc')
  have hball : Metric.ball 0 (4 / 9) ⊆ GPq 3 2 c :=
    fun z hz => hdisk (Metric.ball_subset_closedBall hz)
  have hnonempty : (interior (GPq 3 2 c)).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 (4 / 9), hball, Metric.isOpen_ball, ?_⟩⟩
    simp
  simpa [Complex.finrank_real_complex] using Real.dimH_of_nonempty_interior hnonempty


/-- The principal `(p,q)` disk is forward-invariant, hence contained in
`GPq p q c`, whenever `‖c‖ + r^(p/q) ≤ r`. -/
theorem disk_subset_branch_GPq (p q : ℕ) (hq : 0 < q) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hc : ‖c‖ + r ^ ((p : ℝ) / (q : ℝ)) ≤ r) :
    Metric.closedBall 0 r ⊆ GPq p q c := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hstep : ∀ w, ‖w‖ ≤ r → ‖glynnMapPq p q c w‖ ≤ r := by
    intro w hw
    exact branch_maps_disk_pq p q hq c r hr hc hw (glynnMapPq_spec p q hq c w)
  refine ⟨r, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz'
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih

/-- **H4, general dimension step.** For every rational `p/q > 1`, the
principal filled set has nonempty interior — hence Hausdorff dimension `2` —
whenever `‖c‖ ≤ c_P`. -/
theorem dimH_GPq_eq_two (p q : ℕ) (hq : 0 < q) (hpq : 1 < (p : ℝ) / (q : ℝ))
    (c : ℂ) (hc : ‖c‖ ≤ critParam ((p : ℝ) / (q : ℝ))) :
    dimH (GPq p q c) = 2 := by
  let P : ℝ := (p : ℝ) / (q : ℝ)
  have hP1 : 1 < P := hpq
  have hP0 : 0 < P := by linarith
  have hr0pos : 0 < critRadius P := by
    unfold critRadius
    exact Real.rpow_pos_of_pos hP0 _
  have hc' : ‖c‖ + (critRadius P) ^ P ≤ critRadius P := by
    have hle : ‖c‖ ≤ critRadius P - (critRadius P) ^ P := by
      simpa [P, critParam] using hc
    linarith
  have hdisk : Metric.closedBall 0 (critRadius P) ⊆ GPq p q c :=
    disk_subset_branch_GPq p q hq c (critRadius P) hr0pos.le hc'
  have hball : Metric.ball 0 (critRadius P) ⊆ GPq p q c :=
    fun z hz => hdisk (Metric.ball_subset_closedBall hz)
  have hnonempty : (interior (GPq p q c)).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 (critRadius P), hball,
      Metric.isOpen_ball, ?_⟩⟩
    simpa using hr0pos
  simpa [Complex.finrank_real_complex] using
    Real.dimH_of_nonempty_interior hnonempty

#print axioms GlynnDisks.disk_subset_branch_GPq
#print axioms GlynnDisks.dimH_GPq_eq_two
#print axioms GlynnDisks.dimH_GPq_three_halves_eq_two

/-- The principal square root has nonnegative real part. -/
theorem cpow_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ ((1 : ℂ) / 2)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    refine mul_nonneg (Real.exp_nonneg _) ?_
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have h := (Complex.arg_mem_Ioc w).1
      have him : (log w * ((1 : ℂ) / 2)).im = (log w).im / 2 := by
        rw [Complex.mul_im]; norm_num; ring
      rw [him, Complex.log_im]
      linarith
    · have h := (Complex.arg_mem_Ioc w).2
      have him : (log w * ((1 : ℂ) / 2)).im = (log w).im / 2 := by
        rw [Complex.mul_im]; norm_num; ring
      rw [him, Complex.log_im]
      linarith

/-- Core disk-invariance lemma for real `c < 0`. -/
theorem disk_invariant_of_halfplane
    (g : ℂ → ℂ) (c r : ℝ) (hc : c < 0) (hr : 0 ≤ r)
    (hspec : ∀ z, ‖g z - c‖ ^ 2 = ‖z‖ ^ 3)
    (hhalf : ∀ z, 0 ≤ (g z - c).re)
    (hineq : c ^ 2 + r ^ 3 ≤ r ^ 2) :
    ∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ r := by
  intro z hz
  set ζ : ℂ := g z - c with hζ
  have hgz : g z = ζ + (c : ℂ) := by
    rw [hζ]; ring
  have hsq : ‖g z‖ ^ 2 = c ^ 2 + 2 * c * ζ.re + ‖ζ‖ ^ 2 := by
    rw [hgz, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hmod : ‖ζ‖ ^ 2 = ‖z‖ ^ 3 := by
    rw [hζ]; exact hspec z
  have hzr : ‖z‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz 3
  have hcross : 2 * c * ζ.re ≤ 0 := by
    have h1 : 0 ≤ ζ.re := by rw [hζ]; exact hhalf z
    nlinarith
  have hkey : ‖g z‖ ^ 2 ≤ r ^ 2 := by
    rw [hsq, hmod]
    nlinarith
  calc ‖g z‖ = Real.sqrt (‖g z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hkey
    _ = r := Real.sqrt_sq hr

/-- The real-`c` invariant disk for the principal `(3,2)` map. -/
theorem glynnMapPq_three_halves_disk_real_neg
    (c r : ℝ) (hc : c < 0) (hr : 0 ≤ r)
    (hineq : c ^ 2 + r ^ 3 ≤ r ^ 2) :
    ∀ z, ‖z‖ ≤ r → ‖glynnMapPq 3 2 (c : ℂ) z‖ ≤ r := by
  refine disk_invariant_of_halfplane (glynnMapPq 3 2 (c : ℂ)) c r hc hr ?_ ?_ hineq
  · intro z
    have h := glynnMapPq_spec 3 2 (by norm_num) (c : ℂ) z
    calc ‖glynnMapPq 3 2 (c : ℂ) z - (c : ℂ)‖ ^ 2
        = ‖(glynnMapPq 3 2 (c : ℂ) z - (c : ℂ)) ^ 2‖ := by rw [norm_pow]
      _ = ‖z ^ 3‖ := by rw [h]
      _ = ‖z‖ ^ 3 := by rw [norm_pow]
  · intro z
    have h : glynnMapPq 3 2 (c : ℂ) z - (c : ℂ) = (z ^ 3) ^ ((1 : ℂ) / 2) := by
      unfold glynnMapPq
      rw [add_sub_cancel_left]
      norm_num
    rw [h]
    exact cpow_half_re_nonneg (z ^ 3)

/-- The real-`c` invariant disk is contained in the principal filled set. -/
theorem disk_subset_GPq_three_halves_real_neg
    (c r : ℝ) (hc : c < 0) (hr : 0 ≤ r)
    (hineq : c ^ 2 + r ^ 3 ≤ r ^ 2) :
    Metric.closedBall 0 r ⊆ GPq 3 2 (c : ℂ) := by
  intro z hz
  have hz' : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hstep : ∀ w, ‖w‖ ≤ r → ‖glynnMapPq 3 2 (c : ℂ) w‖ ≤ r :=
    glynnMapPq_three_halves_disk_real_neg c r hc hr hineq
  refine ⟨r, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz'
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih

/-- **H4 for real negative `c`.**  For `c` in `[-2/(3√3), 0)`, the
principal `(3,2)` filled set has nonempty interior, hence dimension `2`. -/
theorem dimH_GPq_three_halves_eq_two_real_neg
    (c : ℝ) (hc_lo : -(2 / (3 * Real.sqrt 3)) ≤ c) (hc_neg : c < 0) :
    dimH (GPq 3 2 (c : ℂ)) = 2 := by
  let r : ℝ := 2 / 3
  have hr : 0 ≤ r := by norm_num
  have hcabs : |c| ≤ 2 / (3 * Real.sqrt 3) := by
    rw [abs_le]
    exact ⟨hc_lo, by linarith⟩
  have hden_nonneg : 0 ≤ 2 / (3 * Real.sqrt 3) := by positivity
  have hc2 : c ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    have h := sq_le_sq.mpr (show |c| ≤ |2 / (3 * Real.sqrt 3)| by
      rwa [abs_of_nonneg hden_nonneg])
    simpa [sq_abs] using h
  have hden : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hineq : c ^ 2 + r ^ 3 ≤ r ^ 2 := by
    rw [hden] at hc2
    norm_num [r]
    linarith
  have hdisk : Metric.closedBall 0 r ⊆ GPq 3 2 (c : ℂ) :=
    disk_subset_GPq_three_halves_real_neg c r hc_neg hr hineq
  have hball : Metric.ball 0 r ⊆ GPq 3 2 (c : ℂ) :=
    fun z hz => hdisk (Metric.ball_subset_closedBall hz)
  have hnonempty : (interior (GPq 3 2 (c : ℂ))).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 r, hball, Metric.isOpen_ball, ?_⟩⟩
    norm_num [r]
  simpa [Complex.finrank_real_complex] using
    Real.dimH_of_nonempty_interior hnonempty

#print axioms GlynnDisks.cpow_half_re_nonneg
#print axioms GlynnDisks.disk_invariant_of_halfplane
#print axioms GlynnDisks.glynnMapPq_three_halves_disk_real_neg
#print axioms GlynnDisks.disk_subset_GPq_three_halves_real_neg
#print axioms GlynnDisks.dimH_GPq_three_halves_eq_two_real_neg

end GlynnDisks
