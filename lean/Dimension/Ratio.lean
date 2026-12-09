import Mathlib

open Filter Topology

/-- If a sequence of real numbers, viewed in ℂ, tends to `Λ`, then `Λ` is real.
This is the logical core of the multiplier-ratio step: two consecutive real
multipliers whose ratio tends to `Λ_γ` force `Λ_γ ∈ ℝ`. -/
theorem real_of_tendsto_ratio
    (M : ℕ → ℝ) (Λ : ℂ)
    (h : Tendsto (fun n : ℕ => ((M (n + 1) : ℂ) / (M n : ℂ))) atTop (𝓝 Λ)) :
    ∃ r : ℝ, Λ = (r : ℂ) := by
  have h0 : Tendsto (fun n : ℕ => (((M (n + 1) : ℂ) / (M n : ℂ)).im)) atTop (𝓝 Λ.im) :=
    (Complex.continuous_im.tendsto Λ).comp h
  have hz : (fun n : ℕ => (((M (n + 1) : ℂ) / (M n : ℂ)).im)) = fun _ => 0 := by
    funext n
    simp
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 Λ.im) := by
    rw [← hz]
    exact h0
  have him : Λ.im = 0 := (tendsto_nhds_unique tendsto_const_nhds hconst).symm
  exact ⟨Λ.re, Complex.ext (by simp) (by simp [him])⟩

#print axioms real_of_tendsto_ratio
