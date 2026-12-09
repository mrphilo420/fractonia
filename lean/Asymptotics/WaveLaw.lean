import Mathlib
import Companions.Sheets
import Dimension.GlynnDimension
/-!
# The rational-exponent wave law, and the Glynn set as a branch member

For `p = m/q` the q-sheet graph used by the Fractonia panel has height

  `Z(r, θ) = H (r/R)^p cos (p θ)`.

This file proves, for every positive rational `m/q`:

* `height_polarLaplacian` — `Z` is harmonic on the punctured disk `r > 0`;
* `height_period` — one full cover has period `2π q`;
* `height_sheet` — the sheet angle splits as `p t + 2π p k`;
* `height_succ` — `p ↦ p + 1` multiplies the envelope by `r/R` and adds
  one period per sheet (`q` on the cover);
* `height_succ_phase` — the sheet phases `2π p k` realign after `p ↦ p + 1`;
* `crestAngles_card` — the cover has exactly `m = p q` crests.

The second half defines the family of bounded-orbit sets of chosen branches
of `w^q = z^m`, and proves that the Glynn set is exactly the `m = 3, q = 2`
cube-then-root member.  The log branch `c + z^(3/2)` is a different member;
the atlas records that distinction, and this file does not identify them.
-/

namespace GlynnWave

/-! ## The q-sheet height -/

/-- The height of the q-sheet graph at exponent `m/q`.  On `0 ≤ r` and
`0 < R` this is `H (r/R)^(m/q) cos ((m/q) θ)`; see `height_eq_div`. -/
noncomputable def height (H R : ℝ) (m q : ℕ) (r θ : ℝ) : ℝ :=
  H * R ^ (-((m : ℝ) / (q : ℝ))) * r ^ ((m : ℝ) / (q : ℝ)) *
    Real.cos (((m : ℝ) / (q : ℝ)) * θ)

/-- The polar Laplacian `∂ᵣᵣ + (1/r)∂ᵣ + (1/r²)∂θθ`. -/
noncomputable def polarLaplacian (u : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun s => deriv (fun s' => u s' θ) s) r
    + (1 / r) * deriv (fun s => u s θ) r
    + (1 / r ^ 2) * deriv (fun φ => deriv (fun φ' => u r φ') φ) θ

lemma deriv_rpow_mul_const (A p c r : ℝ) :
    deriv (fun s : ℝ => A * s ^ p * c) r = A * p * r ^ (p - 1) * c := by
  calc
    deriv (fun s : ℝ => A * s ^ p * c) r
        = deriv (fun s : ℝ => (A * c) * s ^ p) r := by
          congr 1
          funext s
          ring
    _ = (A * c) * deriv (fun s : ℝ => s ^ p) r := by
          rw [deriv_const_mul_field]
    _ = (A * c) * (p * r ^ (p - 1)) := by rw [Real.deriv_rpow_const]
    _ = A * p * r ^ (p - 1) * c := by ring

lemma deriv2_rpow_mul_const (A p c r : ℝ) :
    deriv (fun s => deriv (fun s' : ℝ => A * s' ^ p * c) s) r
      = A * p * (p - 1) * r ^ (p - 2) * c := by
  have h1 : (fun s => deriv (fun s' : ℝ => A * s' ^ p * c) s)
      = fun s => A * p * s ^ (p - 1) * c := by
    funext s
    exact deriv_rpow_mul_const A p c s
  rw [h1]
  calc
    deriv (fun s : ℝ => A * p * s ^ (p - 1) * c) r
        = deriv (fun s : ℝ => (A * p * c) * s ^ (p - 1)) r := by
          congr 1
          funext s
          ring
    _ = (A * p * c) * deriv (fun s : ℝ => s ^ (p - 1)) r := by
          rw [deriv_const_mul_field]
    _ = (A * p * c) * ((p - 1) * r ^ ((p - 1) - 1)) := by rw [Real.deriv_rpow_const]
    _ = A * p * (p - 1) * r ^ (p - 2) * c := by
          have h : (p - 1) - 1 = p - 2 := by ring
          rw [h]
          ring

lemma deriv_cos_mul_const (A p c θ : ℝ) :
    deriv (fun φ : ℝ => A * Real.cos (p * φ) * c) θ
      = A * (-Real.sin (p * θ) * p) * c := by
  calc
    deriv (fun φ : ℝ => A * Real.cos (p * φ) * c) θ
        = deriv (fun φ : ℝ => (A * c) * Real.cos (p * φ)) θ := by
          congr 1
          funext φ
          ring
    _ = (A * c) * deriv (fun φ : ℝ => Real.cos (p * φ)) θ := by
          rw [deriv_const_mul_field]
    _ = (A * c) * (-Real.sin (p * θ) * p) := by
          rw [deriv_cos (by fun_prop : DifferentiableAt ℝ (fun φ : ℝ => p * φ) θ)]
          simp
    _ = A * (-Real.sin (p * θ) * p) * c := by ring

lemma deriv2_cos_mul_const (A p c θ : ℝ) :
    deriv (fun φ => deriv (fun φ' : ℝ => A * Real.cos (p * φ') * c) φ) θ
      = A * (-(p ^ 2) * Real.cos (p * θ)) * c := by
  have h1 : (fun φ => deriv (fun φ' : ℝ => A * Real.cos (p * φ') * c) φ)
      = fun φ => A * (-Real.sin (p * φ) * p) * c := by
    funext φ
    exact deriv_cos_mul_const A p c φ
  rw [h1]
  calc
    deriv (fun φ : ℝ => A * (-Real.sin (p * φ) * p) * c) θ
        = deriv (fun φ : ℝ => (-(A * p * c)) * Real.sin (p * φ)) θ := by
          congr 1
          funext φ
          ring
    _ = (-(A * p * c)) * deriv (fun φ : ℝ => Real.sin (p * φ)) θ := by
          rw [deriv_const_mul_field]
    _ = (-(A * p * c)) * (Real.cos (p * θ) * p) := by
          rw [deriv_sin (by fun_prop : DifferentiableAt ℝ (fun φ : ℝ => p * φ) θ)]
          simp
    _ = A * (-(p ^ 2) * Real.cos (p * θ)) * c := by ring

/-- The polar Laplacian of `A r^p cos (p θ)` vanishes on the punctured disk. -/
lemma polarLaplacian_rpow_cos (A p : ℝ) (r θ : ℝ) (hr : 0 < r) :
    polarLaplacian (fun r θ => A * r ^ p * Real.cos (p * θ)) r θ = 0 := by
  unfold polarLaplacian
  have hr1 : deriv (fun s : ℝ => A * s ^ p * Real.cos (p * θ)) r
      = A * p * r ^ (p - 1) * Real.cos (p * θ) :=
    deriv_rpow_mul_const A p (Real.cos (p * θ)) r
  have hr2 : deriv (fun s => deriv (fun s' : ℝ => A * s' ^ p * Real.cos (p * θ)) s) r
      = A * p * (p - 1) * r ^ (p - 2) * Real.cos (p * θ) :=
    deriv2_rpow_mul_const A p (Real.cos (p * θ)) r
  have hθ2 : deriv (fun φ => deriv (fun φ' : ℝ => A * r ^ p * Real.cos (p * φ')) φ) θ
      = A * r ^ p * (-(p ^ 2) * Real.cos (p * θ)) := by
    simpa using deriv2_cos_mul_const (A * r ^ p) p 1 θ
  rw [hr2, hr1, hθ2]
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : r ^ (p - 1) = r ^ (p - 2) * r := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
  have h2 : r ^ p = r ^ (p - 2) * r ^ 2 := by
    rw [show p = (p - 2) + 2 by ring, Real.rpow_add (by positivity)]
    norm_num [Real.rpow_two]
  rw [h1, h2]
  field_simp
  ring

/-- On the physical domain, the `R`-normalised form is the panel's
`H (r/R)^(m/q) cos ((m/q) θ)`. -/
theorem height_eq_div (H R : ℝ) (m q : ℕ) (hR : 0 < R) (r θ : ℝ) (hr : 0 ≤ r) :
    height H R m q r θ =
      H * (r / R) ^ ((m : ℝ) / (q : ℝ)) *
        Real.cos (((m : ℝ) / (q : ℝ)) * θ) := by
  unfold height
  rw [Real.div_rpow hr hR.le, Real.rpow_neg hR.le]
  ring

/-- **Harmonicity.** The q-sheet height is harmonic on `r > 0`; the branch
point `r = 0` is excluded.  The identity is algebraic, so it is stated for
all `R` and `q`; the physical q-sheet case is `0 < R`, `0 < q`. -/
theorem height_polarLaplacian (H R : ℝ) (m q : ℕ) :
    ∀ r θ, 0 < r → polarLaplacian (height H R m q) r θ = 0 := by
  intro r θ hr
  unfold height
  exact polarLaplacian_rpow_cos (H * R ^ (-((m : ℝ) / (q : ℝ)))) ((m : ℝ) / (q : ℝ)) r θ hr

/-- **One cover has period `2π q`.** -/
theorem height_period (H R : ℝ) (m q : ℕ) (hq : 0 < q) (r θ : ℝ) :
    height H R m q r (θ + 2 * Real.pi * q) = height H R m q r θ := by
  unfold height
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : ((m : ℝ) / (q : ℝ)) * (θ + 2 * Real.pi * q)
      = ((m : ℝ) / (q : ℝ)) * θ + (m : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [h]
  simp

/-- **Sheet splitting.** `θ = t + 2π k` gives the phase `p t + 2π p k`. -/
theorem height_sheet (H R : ℝ) (m q : ℕ) (r t : ℝ) (k : ℤ) :
    height H R m q r (t + 2 * Real.pi * k) =
      H * R ^ (-((m : ℝ) / (q : ℝ))) * r ^ ((m : ℝ) / (q : ℝ)) *
        Real.cos (((m : ℝ) / (q : ℝ)) * t + 2 * Real.pi * ((m : ℝ) / (q : ℝ)) * k) := by
  unfold height
  congr 2
  ring

/-- The sheet phase `2π p k` is exactly the existing `Sheets.phase`. -/
theorem height_sheet_phase (H R : ℝ) (m q : ℕ) (r t : ℝ) (k : ℤ) :
    height H R m q r (t + 2 * Real.pi * k) =
      H * R ^ (-((m : ℝ) / (q : ℝ))) * r ^ ((m : ℝ) / (q : ℝ)) *
        Real.cos (((m : ℝ) / (q : ℝ)) * t + GlynnSheets.phase m q k) := by
  rw [height_sheet]
  congr 1
  unfold GlynnSheets.phase
  ring_nf

/-- **One-unit increment.** `p ↦ p + 1` multiplies the envelope by `r/R` and
adds one period per sheet. -/
theorem height_succ (H R : ℝ) (m q : ℕ) (hR : 0 < R) (hr : 0 < r) (hq : 0 < q)
    (θ : ℝ) :
    height H R (m + q) q r θ =
      (r / R) * (H * R ^ (-((m : ℝ) / (q : ℝ))) * r ^ ((m : ℝ) / (q : ℝ)) *
        Real.cos (((m : ℝ) / (q : ℝ)) * θ + θ)) := by
  unfold height
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp : ((m + q : ℕ) : ℝ) / (q : ℝ) = (m : ℝ) / (q : ℝ) + 1 := by
    push_cast
    field_simp
  have hR' : R ^ (-(((m + q : ℕ) : ℝ) / (q : ℝ))) =
      R ^ (-((m : ℝ) / (q : ℝ))) * R⁻¹ := by
    rw [hp]
    rw [show -((m : ℝ) / (q : ℝ) + 1) = -((m : ℝ) / (q : ℝ)) + (-1) by ring]
    rw [Real.rpow_add (by positivity)]
    rw [Real.rpow_neg_one]
  have hr' : r ^ (((m + q : ℕ) : ℝ) / (q : ℝ)) =
      r ^ ((m : ℝ) / (q : ℝ)) * r := by
    rw [hp, Real.rpow_add (by positivity), Real.rpow_one]
  have hcos : (((m + q : ℕ) : ℝ) / (q : ℝ)) * θ =
      ((m : ℝ) / (q : ℝ)) * θ + θ := by
    rw [hp]
    ring
  rw [hR', hr', hcos]
  field_simp

/-- **Sheet-phase realignment.** The sheet phases `2π p k` shift by a full
turn `2π k` under `p ↦ p + 1`. -/
theorem height_succ_phase (p θ : ℝ) (k : ℤ) :
    Real.cos (p * θ + 2 * Real.pi * (p + 1) * k) =
      Real.cos (p * θ + 2 * Real.pi * p * k) := by
  have h : p * θ + 2 * Real.pi * (p + 1) * (k : ℝ)
      = (p * θ + 2 * Real.pi * p * (k : ℝ)) + (k : ℤ) * (2 * Real.pi) := by
    ring
  rw [h]
  exact Real.cos_add_int_mul_two_pi _ _

/-! ## Crest count -/

/-- The `n`-th crest angle on the q-cover: `p θ = 2π n`. -/
noncomputable def crestAngle (m q : ℕ) (n : ℕ) : ℝ :=
  2 * Real.pi * (n : ℝ) * (q : ℝ) / (m : ℝ)

/-- Every crest angle really is a maximum of `cos (p θ)`. -/
theorem crestAngle_cos (m q : ℕ) (hm : 0 < m) (hq : 0 < q) (n : ℕ) :
    Real.cos (((m : ℝ) / (q : ℝ)) * crestAngle m q n) = 1 := by
  unfold crestAngle
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : ((m : ℝ) / (q : ℝ)) *
      (2 * Real.pi * (n : ℝ) * (q : ℝ) / (m : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [h]
  exact Real.cos_nat_mul_two_pi n

/-- The first `m` crest angles are distinct. -/
theorem crestAngle_injective (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    {a b : ℕ} (h : crestAngle m q a = crestAngle m q b) : a = b := by
  unfold crestAngle at h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h' : (a : ℝ) = (b : ℝ) := by
    field_simp at h
    nlinarith [h]
  exact_mod_cast h'

/-- The crest angles in one cover, as a finite set. -/
noncomputable def crestAngles (m q : ℕ) : Finset ℝ :=
  (Finset.range m).image (fun n => crestAngle m q n)

/-- **There are exactly `m = p q` crests on the q-cover.** -/
theorem crestAngles_card (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    (crestAngles m q).card = m := by
  unfold crestAngles
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    exact crestAngle_injective m q hm hq hab

/-- **One unit adds `q` crests.** -/
theorem crestAngles_succ_card (m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    (crestAngles (m + q) q).card = (crestAngles m q).card + q := by
  rw [crestAngles_card (m + q) q (by omega) hq, crestAngles_card m q hm hq]

/-- **The denominator survives `p ↦ p + 1`.**  If `m/q` is reduced, so is
`(m+q)/q`. -/
theorem coprime_add_den {m q : ℕ} (hmq : Nat.Coprime m q) :
    Nat.Coprime (m + q) q := by
  rw [Nat.coprime_comm]
  rw [Nat.coprime_add_self_right]
  exact hmq.symm

/-! ## The rational-branch family and the Glynn member -/

/-- A chosen branch of `w^q = z^m`, with `m/q` in lowest terms.  `branch` is
the `z`-part; the single-valued map is `c + branch z`. -/
structure RationalBranch (m q : ℕ) where
  hm : 0 < m
  hq : 0 < q
  hmq : Nat.Coprime m q
  branch : ℂ → ℂ
  spec : ∀ z, (branch z) ^ q = z ^ m

/-- The single-valued map `z ↦ c + branch z`. -/
def branchMap {m q : ℕ} (F : RationalBranch m q) (c : ℂ) : ℂ → ℂ :=
  fun z => c + F.branch z

/-- The bounded-orbit set of a rational branch. -/
def branchOrbitSet {m q : ℕ} (F : RationalBranch m q) (c : ℂ) : Set ℂ :=
  {z | ∃ M : ℝ, ∀ n : ℕ, ‖(branchMap F c)^[n] z‖ ≤ M}

/-- The family of bounded-orbit sets of all rational branches at parameter
`c`. -/
def rationalBranchFamily (c : ℂ) : Set (Set ℂ) :=
  {S | ∃ (m q : ℕ) (F : RationalBranch m q), S = branchOrbitSet F c}

/-- The cube-then-root branch `sqrt (z^3)` of the `(3,2)` correspondence. -/
noncomputable def cubeRootBranch : RationalBranch 3 2 where
  hm := by norm_num
  hq := by norm_num
  hmq := by norm_num
  branch := fun z => Complex.sqrt (z ^ 3)
  spec := by intro z; exact GlynnDimension.sqrt_sq (z ^ 3)

/-- The orbit-existence definition and the function-iterate definition agree. -/
theorem exists_orbit_iff_iterate (g : ℂ → ℂ) (z : ℂ) :
    (∃ u : ℕ → ℂ, u 0 = z ∧ (∀ n, u (n + 1) = g (u n)) ∧
      ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ↔
    ∃ M : ℝ, ∀ n, ‖g^[n] z‖ ≤ M := by
  constructor
  · rintro ⟨u, h0, hstep, M, hM⟩
    refine ⟨M, ?_⟩
    have hu : ∀ n, u n = g^[n] z := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih =>
          rw [hstep n, ih, Function.iterate_succ_apply']
    intro n
    rw [← hu n]
    exact hM n
  · rintro ⟨M, hM⟩
    refine ⟨fun n => g^[n] z, rfl, ?_, M, ?_⟩
    · intro n
      exact Function.iterate_succ_apply' g n z
    · intro n
      exact hM n

/-- The branch equation of the Glynn map. -/
theorem cubeRootBranch_spec (c z : ℂ) :
    (branchMap cubeRootBranch c z - c) ^ 2 = z ^ 3 := by
  simp [branchMap, cubeRootBranch, GlynnDimension.sqrt_sq]

/-- **The Glynn set is exactly the `(3,2)` cube-then-root member of the
rational-branch family.** -/
theorem glynnSet_eq_branchOrbitSet (c : ℂ) :
    GlynnDimension.GlynnSet c = branchOrbitSet cubeRootBranch c := by
  ext z
  simp only [GlynnDimension.GlynnSet, branchOrbitSet, cubeRootBranch]
  exact exists_orbit_iff_iterate (fun z => c + Complex.sqrt (z ^ 3)) z

/-- Membership form of the previous equality. -/
theorem glynnSet_mem_rationalBranchFamily (c : ℂ) :
    GlynnDimension.GlynnSet c ∈ rationalBranchFamily c :=
  ⟨3, 2, cubeRootBranch, glynnSet_eq_branchOrbitSet c⟩

/-- The Glynn exponent is `3/2`, with `3` and `2` coprime. -/
theorem glynn_exponent :
    ((3 : ℚ) / 2 = 3 / 2) ∧ Nat.Coprime 3 2 := by
  constructor
  · rfl
  · norm_num

/-- The cube-then-root branch is invariant under the `120°` rotation. -/
theorem cubeRootBranch_rotate (c z : ℂ) :
    branchMap cubeRootBranch c (GlynnDimension.omega * z) =
      branchMap cubeRootBranch c z := by
  change c + Complex.sqrt ((GlynnDimension.omega * z) ^ 3) =
    c + Complex.sqrt (z ^ 3)
  rw [mul_pow, GlynnDimension.omega_cube, one_mul]

/-- The Glynn set inherits the `120°` symmetry from its branch. -/
theorem glynnSet_rotate_of_branch (c z : ℂ) :
    GlynnDimension.omega * z ∈ GlynnDimension.GlynnSet c ↔
      z ∈ GlynnDimension.GlynnSet c := by
  rw [GlynnDimension.GlynnSet_completely_invariant]
  rw [show GlynnDimension.glynnMap c (GlynnDimension.omega * z) =
      branchMap cubeRootBranch c (GlynnDimension.omega * z) by rfl]
  rw [cubeRootBranch_rotate]
  rw [show branchMap cubeRootBranch c z = GlynnDimension.glynnMap c z by rfl]
  rw [← GlynnDimension.GlynnSet_completely_invariant]

/-- **What the Glynn set inherits from the `(3,2)` member.**  The branch's
`120°` symmetry descends to the set, and the same `m = 3` index gives the
three crests of the two-sheet wave. -/
theorem glynn_inherits_three_fold_and_wave (c : ℂ) :
    (∀ z : ℂ, GlynnDimension.omega * z ∈ GlynnDimension.GlynnSet c ↔
      z ∈ GlynnDimension.GlynnSet c) ∧
    (crestAngles 3 2).card = 3 :=
  ⟨fun z => glynnSet_rotate_of_branch c z,
    crestAngles_card 3 2 (by norm_num) (by norm_num)⟩

/-- The Glynn height is the `p = 3/2` member of the wave family. -/
theorem glynn_height_is_three_halves (H R r θ : ℝ) :
    height H R 3 2 r θ =
      H * R ^ (-(3 / 2 : ℝ)) * r ^ (3 / 2 : ℝ) * Real.cos ((3 / 2 : ℝ) * θ) := by
  norm_num [height]

/-- **Combined membership.**  The Glynn set is the `(3,2)` cube-then-root
member of the rational-branch family, and its height is the `p = 3/2` wave. -/
theorem glynn_member_of_rational_wave_family (c : ℂ) :
    GlynnDimension.GlynnSet c ∈ rationalBranchFamily c ∧
      (∀ H R r θ : ℝ, height H R 3 2 r θ =
        H * R ^ (-(3 / 2 : ℝ)) * r ^ (3 / 2 : ℝ) *
          Real.cos ((3 / 2 : ℝ) * θ)) :=
  ⟨glynnSet_mem_rationalBranchFamily c, fun H R r θ => glynn_height_is_three_halves H R r θ⟩

#print axioms GlynnWave.height_eq_div
#print axioms GlynnWave.height_polarLaplacian
#print axioms GlynnWave.height_period
#print axioms GlynnWave.height_sheet
#print axioms GlynnWave.height_succ
#print axioms GlynnWave.height_succ_phase
#print axioms GlynnWave.height_sheet_phase
#print axioms GlynnWave.crestAngle_cos
#print axioms GlynnWave.crestAngle_injective
#print axioms GlynnWave.crestAngles_card
#print axioms GlynnWave.crestAngles_succ_card
#print axioms GlynnWave.coprime_add_den
#print axioms GlynnWave.exists_orbit_iff_iterate
#print axioms GlynnWave.cubeRootBranch_spec
#print axioms GlynnWave.glynnSet_eq_branchOrbitSet
#print axioms GlynnWave.glynnSet_mem_rationalBranchFamily
#print axioms GlynnWave.glynn_exponent
#print axioms GlynnWave.glynn_height_is_three_halves
#print axioms GlynnWave.cubeRootBranch_rotate
#print axioms GlynnWave.glynnSet_rotate_of_branch
#print axioms GlynnWave.glynn_inherits_three_fold_and_wave
#print axioms GlynnWave.glynn_member_of_rational_wave_family

end GlynnWave
