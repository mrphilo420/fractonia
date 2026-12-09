import Mathlib
import Core.GlynnCorrespondence
/-!
# The log branch `z ↦ c + z^(3/2)` and its containment in `K_c`

`Complex.cpow_nat_mul` gives `z ^ (n * y) = (z ^ y) ^ n`. With `y = 3/2` and
`n = 2` this is exactly `(z^(3/2))^2 = z^3`, so the graph of the log branch is
a branch of the `(3,2)` correspondence. The containment `G_c ⊆ K_c` then
follows from the structural lemma of `GlynnCorrespondence.lean`.
-/

namespace GlynnLog

open Complex

/-- The log branch of the `(3,2)` correspondence. -/
noncomputable def gLog (c z : ℂ) : ℂ := c + z ^ ((3 : ℂ) / 2)

/-- Its bounded-orbit set: the `G_c` of the paper. -/
noncomputable def GLog (c : ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k : ℕ, ‖(gLog c)^[k] z‖ ≤ R}

/-- The graph of the log branch lies on the correspondence: `(g z - c)^2 = z^3`. -/
theorem log_branch_spec (c z : ℂ) : (gLog c z - c) ^ 2 = z ^ 3 := by
  unfold gLog
  rw [add_sub_cancel_left]
  have h := Complex.cpow_nat_mul z 2 ((3 : ℂ) / 2)
  norm_num at h
  exact h.symm

/-- `G_c ⊆ K_c` for the log branch, for every `n`. -/
theorem GLog_subset_K (c : ℂ) (n : ℕ) : GLog c ⊆ GlynnCorrespondence.K n c :=
  GlynnCorrespondence.G_subset_K (gLog c) c (log_branch_spec c) n

/-- Nonemptiness transfers: a nonempty log-branch set gives a nonempty `K_c`. -/
theorem K_nonempty_of_GLog (c : ℂ) (n : ℕ) (h : (GLog c).Nonempty) :
    (GlynnCorrespondence.K n c).Nonempty :=
  h.mono (GLog_subset_K c n)

#print axioms GlynnLog.log_branch_spec
#print axioms GlynnLog.GLog_subset_K
#print axioms GlynnLog.K_nonempty_of_GLog

end GlynnLog
