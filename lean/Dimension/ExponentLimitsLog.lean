import Mathlib
import Dimension.GlynnDimension
import Core.GlynnLog
import Asymptotics.WaveLawExt
/-!
# The log branch anticommutes with `ω`, and the curve normalization

Two of the three "honest limits" in `ExponentLimits.lean` are attackable:

* **Log-branch anticommutation.** The numerical test
  `exp((3/2) Log(ω z)) = - exp((3/2) Log z)` is provable once `arg ω = 2π/3`
  is known.  That is `omega_arg` below; the branch-cut condition is made an
  explicit hypothesis (`arg ω + arg z ∈ (-π, π]`).
* **T1/T2 at the set level.** The normalization `t ↦ (t^q, c + t^m)` is a
  bijection from `ℂ` onto the curve `(w - c)^q = z^m`.  This is the
  normalization as a *set*; the complex-manifold isomorphism still needs
  Riemann–Hurwitz, which Mathlib does not have.

T3's Chabauty convergence is not attempted: the correct limit depends on the
topology (the inverse limit of `qℤ` is the solenoid `Ẑ`, not `ℂ`), so there is
no canonical theorem to state without choosing a topology Mathlib also lacks.
-/

namespace ExponentLimitsLog

open Complex

/-! ## `arg ω = 2π/3` -/

/-- `cos (2π/3) = -1/2`. -/
lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- `sin (2π/3) = √3/2`. -/
lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- **`ω` is the primitive cube root `exp(2πi/3)`.** -/
lemma omega_eq_exp :
    GlynnDimension.omega = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  have h : GlynnDimension.omega =
      (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
    simp [GlynnDimension.omega, cos_two_pi_div_three, sin_two_pi_div_three]
  rw [h]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]

/-- **The missing `arg ω = 2π/3`.** -/
lemma omega_arg : Complex.arg GlynnDimension.omega = 2 * Real.pi / 3 := by
  have hmem : (2 * Real.pi / 3 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have h : GlynnDimension.omega =
      (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
    simp [GlynnDimension.omega, cos_two_pi_div_three, sin_two_pi_div_three]
  rw [h]
  have := Complex.arg_cos_add_sin_mul_I (θ := 2 * Real.pi / 3) hmem
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using this

/-- **`log ω = (2π/3) i`.** -/
lemma omega_log : Complex.log GlynnDimension.omega = (2 * Real.pi / 3 : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [Complex.log_re, GlynnDimension.norm_omega]
    simp
  · rw [Complex.log_im, omega_arg]
    simp

/-- **`ω^(3/2) = -1`.** -/
lemma omega_cpow_three_halves : GlynnDimension.omega ^ ((3 : ℂ) / 2) = -1 := by
  have hω0 : GlynnDimension.omega ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [GlynnDimension.norm_omega]; norm_num)
  rw [Complex.cpow_def]
  simp only [hω0, ite_false]
  rw [omega_log]
  have hexp : (2 * (Real.pi : ℂ) / 3) * Complex.I * ((3 : ℂ) / 2) =
      (Real.pi : ℂ) * Complex.I := by
    ring
  rw [hexp, Complex.exp_pi_mul_I]

/-! ## Anticommutation -/

/-- **The log branch anticommutes with `ω`.** If `z ≠ 0` and the arguments add
without crossing the cut (`arg ω + arg z ∈ (-π, π]`), then
`(ω z)^(3/2) = -(z^(3/2))`. -/
theorem log_branch_anticommutes {z : ℂ} (hz : z ≠ 0)
    (harg : Complex.arg GlynnDimension.omega + Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi) :
    (GlynnDimension.omega * z) ^ ((3 : ℂ) / 2) = -(z ^ ((3 : ℂ) / 2)) := by
  have hω0 : GlynnDimension.omega ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [GlynnDimension.norm_omega]; norm_num)
  have hmul0 : GlynnDimension.omega * z ≠ 0 := mul_ne_zero hω0 hz
  have hlog : Complex.log (GlynnDimension.omega * z) =
      Complex.log GlynnDimension.omega + Complex.log z :=
    Complex.log_mul hω0 hz harg
  have h1 : (GlynnDimension.omega * z) ^ ((3 : ℂ) / 2) =
      Complex.exp (Complex.log (GlynnDimension.omega * z) * ((3 : ℂ) / 2)) := by
    rw [Complex.cpow_def]
    simp only [hmul0, ite_false]
  have h2 : z ^ ((3 : ℂ) / 2) =
      Complex.exp (Complex.log z * ((3 : ℂ) / 2)) := by
    rw [Complex.cpow_def]
    simp only [hz, ite_false]
  rw [h1, h2, hlog, add_mul, Complex.exp_add]
  have h3 : Complex.exp (Complex.log GlynnDimension.omega * ((3 : ℂ) / 2)) = -1 := by
    rw [omega_log]
    have hexp : (2 * (Real.pi : ℂ) / 3) * Complex.I * ((3 : ℂ) / 2) =
        (Real.pi : ℂ) * Complex.I := by
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [h3]
  ring

/-- **The log branch, restated for `gLog`:** `gLog c (ω z) = 2c - gLog c z`. -/
theorem gLog_anticommutes (c : ℂ) {z : ℂ} (hz : z ≠ 0)
    (harg : Complex.arg GlynnDimension.omega + Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi) :
    GlynnLog.gLog c (GlynnDimension.omega * z) = 2 * c - GlynnLog.gLog c z := by
  unfold GlynnLog.gLog
  rw [log_branch_anticommutes hz harg]
  ring

/-! ## T1/T2 at the set level: the normalization is a bijection -/

/-- **The normalization is a bijection onto the curve.** `t ↦ (t^q, c + t^m)`
is a bijection from `ℂ` onto `{(z,w) : (w-c)^q = z^m}` when `gcd(m,q) = 1`.
This is the set-level content of the normalization; the complex-manifold
isomorphism (and Riemann–Hurwitz) is not formalized. -/
theorem curve_normalization_bijective {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.Coprime m q) (c : ℂ) :
    Function.Bijective
      (fun t : ℂ => (⟨(t ^ q, c + t ^ m), by
        show ((c + t ^ m) - c) ^ q = (t ^ q) ^ m
        rw [add_sub_cancel_left, ← pow_mul, ← pow_mul, Nat.mul_comm]⟩ :
        {p : ℂ × ℂ // (p.2 - c) ^ q = p.1 ^ m})) := by
  constructor
  · intro t t' ht
    have hval : (t ^ q, c + t ^ m) = (t' ^ q, c + t' ^ m) := Subtype.ext_iff.mp ht
    exact GlynnWaveExt.nu_injective hm hq h c (by simpa [GlynnWaveExt.nu] using hval)
  · intro p
    obtain ⟨t, ht⟩ := GlynnWaveExt.nu_surjective hm hq h c p.val p.property
    exact ⟨t, Subtype.ext (by simpa [GlynnWaveExt.nu] using ht)⟩

#print axioms ExponentLimitsLog.cos_two_pi_div_three
#print axioms ExponentLimitsLog.sin_two_pi_div_three
#print axioms ExponentLimitsLog.omega_eq_exp
#print axioms ExponentLimitsLog.omega_arg
#print axioms ExponentLimitsLog.omega_log
#print axioms ExponentLimitsLog.omega_cpow_three_halves
#print axioms ExponentLimitsLog.log_branch_anticommutes
#print axioms ExponentLimitsLog.gLog_anticommutes
#print axioms ExponentLimitsLog.curve_normalization_bijective

end ExponentLimitsLog
