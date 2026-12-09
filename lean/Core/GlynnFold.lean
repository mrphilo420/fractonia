import Mathlib

/-!
# The parabolic 2-cycle system at `c = -1/5`

This file formalizes the **system** solved by the Krawczyk certificate
`pc_fold_certificate.py`, and the reduction from a solution of that system
to a parabolic 2-cycle.

The numerical certificate is Arb/Krawczyk, not Lean.  The residual predicate
`KrawczykFoldWitness` records exactly what the certificate supplies; the
theorem below is the unconditional conditional reduction.

Status: CONDITIONAL on `KrawczykFoldWitness`; that predicate is
`PROVED-COMPUTER-ASSISTED` by the Arb script.
-/

set_option autoImplicit false

namespace GlynnFold

open Complex

/-- The principal power map at real exponent `P`. -/
noncomputable def f (c : ℂ) (P : ℝ) (z : ℂ) : ℂ :=
  z ^ (P : ℂ) + c

/-- The square system used by the Krawczyk certificate:
`f c P z = conj z` and multiplier `1`. -/
def FoldSystem (c : ℂ) (x y P : ℝ) : Prop :=
  let z : ℂ := ⟨x, y⟩
  f c P z = star z ∧ P ^ 2 * (x ^ 2 + y ^ 2) ^ (P - 1) = 1

/-- A full parabolic 2-cycle: both conjugate points cycle, and the multiplier
product is `1`. -/
def IsParabolic2Cycle (c : ℂ) (P : ℝ) (z : ℂ) : Prop :=
  f c P z = star z ∧ f c P (star z) = z ∧
    P ^ 2 * (Complex.normSq z) ^ (P - 1) = 1

/-- If `c` is real and `z` is in the lower half-plane, then
`f c P z = conj z` implies `f c P (conj z) = z`. -/
theorem fold_conj (c : ℂ) (P : ℝ) (x y : ℝ) (hc : star c = c) (hy : y < 0)
    (h : f c P ⟨x, y⟩ = star (⟨x, y⟩ : ℂ)) :
    f c P (star (⟨x, y⟩ : ℂ)) = ⟨x, y⟩ := by
  set z : ℂ := ⟨x, y⟩
  have harg : z.arg ≠ Real.pi := by
    intro hpi
    have him : z.im = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
    simp [z] at him
    linarith
  have hconj : star (z ^ (P : ℂ)) = (star z) ^ (P : ℂ) := by
    have hcp := Complex.conj_cpow z (P : ℂ) harg
    -- hcp : conj z ^ P = conj (z ^ conj P)
    simpa using hcp.symm
  have h' : star (f c P z) = z := by
    rw [h]
    simp
  unfold f at h' ⊢
  rw [star_add, hconj, hc] at h'
  simpa [f] using h'

/-- The Krawczyk box: the numerical certificate proves this predicate. -/
def KrawczykFoldWitness : Prop :=
  ∃ x y P : ℝ,
    FoldSystem (-1/5 : ℂ) x y P ∧
      |x + 0.38863170928543| < 1e-8 ∧
      |y + 0.22388669252834| < 1e-8 ∧
      |P - 1.53201167112267| < 1e-8

/-- A Krawczyk witness gives a parabolic 2-cycle. -/
theorem parabolic_cycle_of_witness (h : KrawczykFoldWitness) :
    ∃ x y P : ℝ, IsParabolic2Cycle (-1/5 : ℂ) P (⟨x, y⟩ : ℂ) := by
  obtain ⟨x, y, P, hsys, hx, hybox, hP⟩ := h
  have hy : y < 0 := by
    have := abs_lt.mp hybox
    linarith
  refine ⟨x, y, P, ?_, ?_, ?_⟩
  · exact hsys.1
  · exact fold_conj (-1/5 : ℂ) P x y (by simp) hy hsys.1
  · simpa [Complex.normSq, pow_two] using hsys.2

end GlynnFold
