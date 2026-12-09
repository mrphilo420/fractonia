import Mathlib
import Dimension.GlynnDimension
import Core.GlynnLogZero
import Core.GlynnZero
import Core.GlynnEscape
/-!
# The cusp is on the attractor at `c_M`

The critical value `c_M` is in `Filled32 c_M`, and so are `0` and `c̄_M`.
This is the formal part of Proposition 5 in `proofs-round3.md`: the cusp is
not off the attractor, so the transversality failure at `c_M` is on `J`.

The orbit `0 ↦ c_M ↦ c̄_M ↦ c̄_M` is the witness. The identities
`c_M^3 = c̄_M^3 = −27` and `(c̄_M − c_M)^2 = −27` make every step a branch of
the `(3,2)` correspondence.
-/

namespace GlynnCusp

open Complex GlynnDimension

lemma sqrt3_sq_complex : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow]
  norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma cMfixed_sub_cM_sq : (cMfixed - cM) ^ 2 = -27 := by
  simp [GlynnDimension.cM, GlynnDimension.cMfixed]
  ring_nf
  norm_num [Complex.I_mul_I, sqrt3_sq_complex]

lemma cM_cube : cM ^ 3 = -27 := by
  rw [← GlynnLog.log_branch_spec cM cM, GlynnLogZero.gLog_cM_cM]
  simp [GlynnDimension.cM]
  ring_nf
  norm_num [Complex.I_mul_I, sqrt3_sq_complex]

lemma cMfixed_cube : cMfixed ^ 3 = -27 := by
  have h : (cMfixed - cM) ^ 2 = cMfixed ^ 3 := by
    rw [← GlynnLog.log_branch_spec cM cMfixed, GlynnLogZero.cMfixed_fixed]
  rw [← h, cMfixed_sub_cM_sq]

/-- Every branch at `c_M` satisfies `‖w - c_M‖ = ‖z‖^(3/2)`. -/
lemma norm_branch_sub {z w : ℂ} (hb : Branch32 cM z w) :
    ‖w - cM‖ = ‖z‖ ^ ((3 : ℝ) / 2) := by
  unfold Branch32 at hb
  have h2 : ‖w - cM‖ ^ 2 = ‖z‖ ^ 3 := by
    rw [← norm_pow, hb, norm_pow]
  have hsq : ‖w - cM‖ = Real.sqrt (‖z‖ ^ 3) := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- Beyond radius `4`, every branch of the `(3,2)` correspondence grows by at
least `1`. -/
lemma escape_branch {z w : ℂ} (hz : 4 ≤ ‖z‖) (hb : Branch32 cM z w) :
    ‖z‖ + 1 ≤ ‖w‖ := by
  have hsub := norm_branch_sub hb
  have hnorm : ‖w - cM‖ - ‖cM‖ ≤ ‖w‖ := by
    linarith [norm_sub_le w cM]
  rw [GlynnLogZero.norm_cM, hsub] at hnorm
  have hsqrt : 2 * ‖z‖ ≤ ‖z‖ ^ ((3 : ℝ) / 2) := by
    rw [GlynnZero.rpow_three_halves _ (norm_nonneg _)]
    have h2 : (2 : ℝ) ≤ Real.sqrt ‖z‖ := by
      have h := Real.sqrt_le_sqrt hz
      norm_num at h
      exact h
    nlinarith [norm_nonneg z]
  linarith

/-- No point of modulus at least `4` is in the filled set: its orbit grows by
at least `1` per step. -/
theorem not_mem_Filled32_of_four_le {z : ℂ} (hz : 4 ≤ ‖z‖) :
    z ∉ Filled32 cM := by
  rintro ⟨u, h0, hb, R, hR⟩
  have hgrowth : ∀ n : ℕ, ‖z‖ + (n : ℝ) ≤ ‖u n‖ := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
        have h4 : 4 ≤ ‖u n‖ := by
          linarith
        have hstep := escape_branch h4 (hb n)
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (R - ‖z‖)
  have hlt : R < ‖u n‖ := by
    have : (n : ℝ) > R - ‖z‖ := hn
    linarith [hgrowth n]
  exact not_le_of_gt hlt (hR n)

/-- `Filled32` is the `n = 1` bounded-orbit set of `GlynnCorrespondence.K`. -/
theorem Filled32_eq_K_one (c : ℂ) : Filled32 c = GlynnCorrespondence.K 1 c := by
  ext z
  simp [Filled32, GlynnCorrespondence.K, GlynnCorrespondence.BranchN, Branch32]

/-- `K_{c_M}` is compact: reuse the compactness of the `n = 1` orbit set. -/
theorem isCompact_Filled32_cM : IsCompact (Filled32 cM) := by
  rw [Filled32_eq_K_one]
  exact GlynnEscape.K_compact 1 (by norm_num) cM

/-- `K_{c_M}` is closed. -/
theorem isClosed_Filled32_cM : IsClosed (Filled32 cM) :=
  isCompact_Filled32_cM.isClosed

/-- The escaping postcritical point `3/2 - (9√3/2)i` is not in the filled set. -/
theorem escaping_postcritical_not_mem :
    ((3 / 2 : ℂ) - ((9 * Real.sqrt 3 / 2 : ℝ) : ℂ) * I) ∉ Filled32 cM := by
  apply not_mem_Filled32_of_four_le
  have h := GlynnLogZero.norm_second
  have h4 : (4 : ℝ) ≤ Real.sqrt 63 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 63 by norm_num), Real.sqrt_nonneg 63]
  rw [h]
  exact h4

/-- The orbit `0 ↦ c_M ↦ c̄_M ↦ c̄_M` is bounded, so `0 ∈ K_{c_M}`. -/
theorem zero_mem_Filled32 : (0 : ℂ) ∈ Filled32 cM := by
  refine ⟨fun n => match n with | 0 => 0 | 1 => cM | _ + 2 => cMfixed,
    rfl, ?_, 4, ?_⟩
  · intro n
    unfold Branch32
    match n with
    | 0 => simp
    | 1 => rw [cMfixed_sub_cM_sq, cM_cube]
    | _ + 2 => rw [cMfixed_sub_cM_sq, cMfixed_cube]
  · intro n
    match n with
    | 0 => simp
    | 1 => rw [GlynnLogZero.norm_cM]; norm_num
    | _ + 2 => rw [GlynnLogZero.norm_cMfixed]; norm_num

/-- `c_M` itself is in `K_{c_M}`: `c_M ↦ c̄_M ↦ c̄_M`. -/
theorem cM_mem_Filled32 : cM ∈ Filled32 cM := by
  refine ⟨fun n => match n with | 0 => cM | _ + 1 => cMfixed, rfl, ?_, 4, ?_⟩
  · intro n
    unfold Branch32
    match n with
    | 0 => rw [cMfixed_sub_cM_sq, cM_cube]
    | _ + 1 => rw [cMfixed_sub_cM_sq, cMfixed_cube]
  · intro n
    match n with
    | 0 => rw [GlynnLogZero.norm_cM]; norm_num
    | _ + 1 => rw [GlynnLogZero.norm_cMfixed]; norm_num

/-- The repelling fixed point `c̄_M` is in `K_{c_M}`. -/
theorem cMfixed_mem_Filled32 : cMfixed ∈ Filled32 cM := by
  refine ⟨fun _ => cMfixed, rfl, ?_, 4, ?_⟩
  · intro n
    unfold Branch32
    rw [cMfixed_sub_cM_sq, cMfixed_cube]
  · intro n
    rw [GlynnLogZero.norm_cMfixed]; norm_num

#print axioms GlynnCusp.not_mem_Filled32_of_four_le
#print axioms GlynnCusp.Filled32_eq_K_one
#print axioms GlynnCusp.isCompact_Filled32_cM
#print axioms GlynnCusp.isClosed_Filled32_cM
#print axioms GlynnCusp.escaping_postcritical_not_mem
#print axioms GlynnCusp.zero_mem_Filled32
#print axioms GlynnCusp.cM_mem_Filled32
#print axioms GlynnCusp.cMfixed_mem_Filled32

end GlynnCusp
