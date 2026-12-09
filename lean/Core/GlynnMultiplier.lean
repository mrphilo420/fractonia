import Mathlib
import Core.GlynnDeriv
/-!
# The multiplier formula

At a point of the slit plane the derivative of the log branch is
`(3/2) z^(1/2)`, whose modulus is `(3/2) sqrt ‖z‖`.
-/

namespace GlynnMultiplier

/-- Modulus of the derivative at a slit-plane point. -/
theorem norm_deriv_gLog (z : ℂ) :
    ‖(3 / 2 : ℂ) * z ^ ((1 : ℂ) / 2)‖ = (3 / 2) * Real.sqrt ‖z‖ := by
  rw [norm_mul]
  have h1 : ‖z ^ ((1 : ℂ) / 2)‖ = ‖z‖ ^ ((1 : ℝ) / 2) := by
    simpa using Complex.norm_cpow_real z ((1 : ℝ) / 2)
  rw [h1, Real.sqrt_eq_rpow]
  norm_num

/-- At a fixed point of the log branch the multiplier has modulus
`(3/2) sqrt ‖z‖`. -/
theorem multiplier_fixed (c z : ℂ) (hz : z ∈ Complex.slitPlane)
    (_hfix : z = GlynnLog.gLog c z) :
    ∃ mu : ℂ, HasDerivAt (GlynnLog.gLog c) mu z ∧
      ‖mu‖ = (3 / 2) * Real.sqrt ‖z‖ := by
  refine ⟨(3 / 2 : ℂ) * z ^ ((1 : ℂ) / 2), GlynnDeriv.hasDerivAt_gLog c z hz, ?_⟩
  exact norm_deriv_gLog z

/-- A fixed point is attracting exactly when `‖z‖ < 4/9`. -/
theorem attracting_iff (z : ℂ) :
    (3 / 2) * Real.sqrt ‖z‖ < 1 ↔ ‖z‖ < 4 / 9 := by
  have hx : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : (3 / 2) * Real.sqrt ‖z‖ < 1 ↔ Real.sqrt ‖z‖ < 2 / 3 := by
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : Real.sqrt ((4 / 9 : ℝ)) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h2]
  exact Real.sqrt_lt_sqrt_iff hx

#print axioms GlynnMultiplier.norm_deriv_gLog
#print axioms GlynnMultiplier.multiplier_fixed
#print axioms GlynnMultiplier.attracting_iff

/-- Derivative of the `n`-th iterate of the log branch: the product of the
derivatives along the orbit. -/
theorem hasDerivAt_iterate_gLog (c : ℂ) (n : ℕ) (z : ℂ)
    (h : ∀ i < n, (GlynnLog.gLog c)^[i] z ∈ Complex.slitPlane) :
    HasDerivAt ((GlynnLog.gLog c)^[n])
      (Finset.prod (Finset.range n)
        (fun i => ((3 / 2 : ℂ) * ((GlynnLog.gLog c)^[i] z) ^ ((1 : ℂ) / 2)))) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
      have ih' := ih (fun i hi => h i (by omega))
      have hg := GlynnDeriv.hasDerivAt_gLog c ((GlynnLog.gLog c)^[n] z) (h n (by omega))
      have hcomp := hg.comp z ih'
      have hfun : (GlynnLog.gLog c) ∘ ((GlynnLog.gLog c)^[n]) = (GlynnLog.gLog c)^[n+1] := by
        funext y
        exact (Function.iterate_succ_apply' _ _ _).symm
      rw [hfun] at hcomp
      have hval :
          ((3 / 2 : ℂ) * ((GlynnLog.gLog c)^[n] z) ^ ((1 : ℂ) / 2)) *
            (Finset.prod (Finset.range n)
              (fun i => ((3 / 2 : ℂ) * ((GlynnLog.gLog c)^[i] z) ^ ((1 : ℂ) / 2)))) =
          Finset.prod (Finset.range (n + 1))
            (fun i => ((3 / 2 : ℂ) * ((GlynnLog.gLog c)^[i] z) ^ ((1 : ℂ) / 2))) := by
        rw [Finset.prod_range_succ]
        ring
      rwa [hval] at hcomp

#print axioms GlynnMultiplier.hasDerivAt_iterate_gLog


/-- The cycle multiplier: for a periodic point of period `n`, the modulus of
the multiplier is `(3/2)^n sqrt(prod ‖z_i‖)`. -/
theorem cycle_multiplier (c z : ℂ) (n : ℕ) (_hn : 0 < n)
    (h : ∀ i < n, (GlynnLog.gLog c)^[i] z ∈ Complex.slitPlane)
    (_hper : (GlynnLog.gLog c)^[n] z = z) :
    ∃ mu : ℂ, HasDerivAt ((GlynnLog.gLog c)^[n]) mu z ∧
      ‖mu‖ = (3 / 2) ^ n *
        Real.sqrt (Finset.prod (Finset.range n)
          (fun i => ‖(GlynnLog.gLog c)^[i] z‖)) := by
  refine ⟨_, hasDerivAt_iterate_gLog c n z h, ?_⟩
  rw [norm_prod]
  have hf : ∀ i ∈ Finset.range n,
      ‖(3 / 2 : ℂ) * ((GlynnLog.gLog c)^[i] z) ^ ((1 : ℂ) / 2)‖ =
      (3 / 2) * Real.sqrt ‖(GlynnLog.gLog c)^[i] z‖ :=
    fun i _ => norm_deriv_gLog _
  rw [Finset.prod_congr rfl hf]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  congr 1
  rw [Real.sqrt_prod (Finset.range n) (fun i _ => norm_nonneg _)]

#print axioms GlynnMultiplier.cycle_multiplier

end GlynnMultiplier
