import Mathlib

/-!
# The family `z ↦ z^(3n/2n) + c`

For every `n ≥ 1` the rational exponent `3n/2n` reduces to `3/2`, so the
principal-root map does not depend on `n`. This file proves the exponent
identity and transports the bounded-orbit set across it.

The correspondence `(w-c)^(2n) = z^(3n)` is a different object: it has `2n`
branches, and is treated in the paper's prose, not here.
-/

namespace GlynnFamily

/-- Principal-root set of `z ↦ c + z^p`: points with a bounded forward orbit. -/
noncomputable def G (p : ℝ) (c : ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ n : ℕ, ‖(fun w : ℂ => c + w ^ (p : ℂ))^[n] z‖ ≤ R}

/-- `3n/2n = 3/2` for every positive `n`. -/
theorem exponent_reduce (n : ℕ) (hn : 0 < n) :
    (3 * (n : ℝ)) / (2 * (n : ℝ)) = (3 : ℝ) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Equal exponents give equal principal-root sets. -/
theorem G_congr {p q : ℝ} (h : p = q) (c : ℂ) : G p c = G q c := by
  subst h
  rfl

/-- The principal-root set of `3n/2n` is the Glynn set of `3/2`, for every `n`. -/
theorem G_three_n (n : ℕ) (hn : 0 < n) (c : ℂ) :
    G ((3 * (n : ℝ)) / (2 * (n : ℝ))) c = G ((3 : ℝ) / 2) c :=
  G_congr (exponent_reduce n hn) c

#print axioms GlynnFamily.exponent_reduce
#print axioms GlynnFamily.G_congr
#print axioms GlynnFamily.G_three_n

end GlynnFamily
