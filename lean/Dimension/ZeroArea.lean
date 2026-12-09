import Mathlib

/-!
# Abstract zero-area reduction

This module isolates the measure-theoretic reduction behind the F4 area
certificate. It is deliberately abstract: the geometric area cover, the
cusp-weighted super-solution, and its Arb contraction are inputs. No axiom and
no `sorry` is used.

The intended instantiation is
`K = Filled32 cM`,
`L = L_2`,
`h x = |x-cM|^(-2/3) + 0.53|x-conj cM|^(-2/3) - 0.22`,
with the Arb certificate supplying `hcontract`. The analytic inputs
`hcover`, `hbase`, `hint`, and `hmeas` are not proved here. In particular this
module does **not** prove `volume (Filled32 cM) = 0`; it proves the abstract
implication from those hypotheses.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ZeroArea

/-- If a set has measure bounded by a sequence whose integrals decay
geometrically, then the set has measure zero. -/
theorem measure_zero_of_lintegral_decay
    {α : Type*} [MeasureSpace α] (μ : Measure α) (K : Set α)
    (S : ℕ → α → ℝ≥0∞) (C ρ : ℝ≥0∞)
    (hρ : ρ < 1) (hC : C ≠ ⊤)
    (hcover : ∀ n, μ K ≤ ∫⁻ x, S n x)
    (hdecay : ∀ n, ∫⁻ x, S n x ≤ C * ρ ^ n) :
    μ K = 0 := by
  have hbound : ∀ n, μ K ≤ C * ρ ^ n := fun n => (hcover n).trans (hdecay n)
  have htend : Filter.Tendsto (fun n : ℕ => C * ρ ^ n) Filter.atTop (𝓝 0) := by
    simpa using
      (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ) (Or.inr hC))
  have hconst : Filter.Tendsto (fun _ : ℕ => μ K) Filter.atTop (𝓝 (μ K)) :=
    tendsto_const_nhds
  have hle : μ K ≤ 0 :=
    le_of_tendsto_of_tendsto hconst htend (Filter.Eventually.of_forall hbound)
  exact nonpos_iff_eq_zero.mp hle

/-- Iterating a positive homogeneous monotone operator contraction gives
geometric decay of the iterates. -/
theorem iterate_le_of_super_solution
    {α : Type*} (L : (α → ℝ≥0∞) → α → ℝ≥0∞)
    (S : ℕ → α → ℝ≥0∞) (h : α → ℝ≥0∞) (ρ : ℝ≥0∞)
    (hmono : Monotone L)
    (hhom : ∀ (c : ℝ≥0∞) (f : α → ℝ≥0∞),
      L (fun x => c * f x) = fun x => c * L f x)
    (hrec : ∀ n, S (n + 1) = L (S n))
    (hbase : S 0 ≤ h)
    (hcontract : L h ≤ fun x => ρ * h x) :
    ∀ n, S n ≤ fun x => ρ ^ n * h x := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
      rw [hrec n]
      calc
        L (S n) ≤ L (fun x => ρ ^ n * h x) := hmono ih
        _ = fun x => ρ ^ n * L h x := hhom (ρ ^ n) h
        _ ≤ fun x => ρ ^ n * (ρ * h x) := by
          intro x
          exact mul_le_mul_right (hcontract x) _
        _ = fun x => ρ ^ (n + 1) * h x := by
          funext x
          rw [pow_succ]
          ring

/-- **Abstract area-zero theorem.** The area cover, the base bound, the
integrability of `h`, and the super-solution contraction are explicit
hypotheses. The conclusion is kernel-checked. -/
theorem area_eq_zero_of_super_solution
    {α : Type*} [MeasureSpace α] (μ : Measure α) (K : Set α)
    (S : ℕ → α → ℝ≥0∞) (L : (α → ℝ≥0∞) → α → ℝ≥0∞)
    (h : α → ℝ≥0∞) (ρ : ℝ≥0∞)
    (hρ : ρ < 1)
    (hmeas : Measurable h)
    (hint : ∫⁻ x, h x ≠ ⊤)
    (hcover : ∀ n, μ K ≤ ∫⁻ x, S n x)
    (hmono : Monotone L)
    (hhom : ∀ (c : ℝ≥0∞) (f : α → ℝ≥0∞),
      L (fun x => c * f x) = fun x => c * L f x)
    (hrec : ∀ n, S (n + 1) = L (S n))
    (hbase : S 0 ≤ h)
    (hcontract : L h ≤ fun x => ρ * h x) :
    μ K = 0 := by
  have hle : ∀ n, S n ≤ fun x => ρ ^ n * h x :=
    iterate_le_of_super_solution L S h ρ hmono hhom hrec hbase hcontract
  have hdecay : ∀ n, ∫⁻ x, S n x ≤ (∫⁻ x, h x) * ρ ^ n := by
    intro n
    calc
      ∫⁻ x, S n x ≤ ∫⁻ x, ρ ^ n * h x := lintegral_mono (hle n)
      _ = ρ ^ n * ∫⁻ x, h x := lintegral_const_mul (ρ ^ n) hmeas
      _ = (∫⁻ x, h x) * ρ ^ n := by rw [mul_comm]
  exact measure_zero_of_lintegral_decay μ K S (∫⁻ x, h x) ρ hρ hint hcover hdecay

#print axioms measure_zero_of_lintegral_decay
#print axioms iterate_le_of_super_solution
#print axioms area_eq_zero_of_super_solution

end ZeroArea
