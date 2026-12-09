import Mathlib
import Core.GlynnLog
/-!
# The derivative of the log branch

`g(z) = c + z^(3/2)` is holomorphic on the slit plane, with derivative
`(3/2) z^(1/2)`. At a fixed point this gives the multiplier formula
`|λ| = (3/2) sqrt |z|`.
-/

namespace GlynnDeriv

/-- Derivative of the log branch on the slit plane. -/
theorem hasDerivAt_gLog (c z : ℂ) (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (GlynnLog.gLog c) ((3 / 2 : ℂ) * z ^ ((1 : ℂ) / 2)) z := by
  have h : HasDerivAt (fun y : ℂ => y ^ ((3 : ℂ) / 2))
      ((3 / 2 : ℂ) * z ^ ((3 : ℂ) / 2 - 1) * 1) z :=
    HasDerivAt.cpow_const (hasDerivAt_id z) hz
  have h' : HasDerivAt (fun y : ℂ => c + y ^ ((3 : ℂ) / 2))
      ((3 / 2 : ℂ) * z ^ ((3 : ℂ) / 2 - 1) * 1) z :=
    h.const_add c
  have hexp : ((3 : ℂ) / 2 - 1) = (1 : ℂ) / 2 := by norm_num
  have hfun : GlynnLog.gLog c = fun y : ℂ => c + y ^ ((3 : ℂ) / 2) := by
    funext y
    rfl
  rw [hfun]
  simpa [hexp, mul_one] using h'

/-- At a fixed point of the log branch the multiplier is `(3/2) z^(1/2)`. -/
theorem multiplier_at_fixed (c z : ℂ) (hz : z ∈ Complex.slitPlane)
    (_hfix : z = GlynnLog.gLog c z) :
    HasDerivAt (GlynnLog.gLog c) ((3 / 2 : ℂ) * z ^ ((1 : ℂ) / 2)) z :=
  hasDerivAt_gLog c z hz

#print axioms GlynnDeriv.hasDerivAt_gLog
#print axioms GlynnDeriv.multiplier_at_fixed

end GlynnDeriv
