import Mathlib

/-!
# A Misiurewicz point for the (3,2) unicritical correspondence

Machine check of the algebra, the orbital structure, and the multiplier behind
the note's main theorem, its least-postcritical-set proposition, and its
two-step ansatz.

The correspondence is encoded algebraically as
`Branch c z w : (w - c)^2 = z^3`, so no branch of `z^(3/2)` is ever chosen.
The file checks:

* the parameter `c = 3/2 - (3√3/2)i` and the branch values at `c` and `cbar`;
* the escape lemma: above radius `3√7` every branch increases the modulus;
* the two-step branch structure at `c` and `cbar` (each has children `cbar`, `w`);
* uniqueness: every bounded forward orbit from `0` is `0 → c → cbar → cbar`;
* the two-step ansatz of Proposition 3.1, in the `(3,2)` case and the general
  `(p,q)` case, and the postcritical-set count of Proposition 4.1;
* the multiplier at the fixed point `cbar` (Theorem 3.3): the branch
  `z ↦ c + z^(3/2)` is realized as the principal branch `c + z · √z` (so
  `√cbar = tbar`), it fixes `cbar`, its holomorphic derivative at `cbar` is
  `(3/2) tbar`, of modulus `3√3/2 > 1`; the multiplier is defined as the
  derivative, and `branchMap_repelling` proves `cbar` is a repelling fixed
  point;
* the Euler characteristic of the orbifold `(2,3,3,∞)`.
-/

noncomputable section

namespace Glynn

open Complex

/-- √3 as a real number. -/
def s : ℝ := Real.sqrt 3

lemma s_sq : s ^ 2 = 3 := by
  unfold s
  exact Real.sq_sqrt (by norm_num)

/-- The Misiurewicz parameter. -/
def c : ℂ := (3 / 2 : ℝ) - ((3 * s / 2 : ℝ) : ℂ) * I

/-- Its conjugate: the fixed point of the critical orbit. -/
def cbar : ℂ := (3 / 2 : ℝ) + ((3 * s / 2 : ℝ) : ℂ) * I

/-- A square root of `c`, used to evaluate the branch `c^(3/2)`. -/
def t : ℂ := (3 / 2 : ℝ) - ((s / 2 : ℝ) : ℂ) * I

/-- The conjugate of `t`; a square root of `cbar`. -/
def tbar : ℂ := (3 / 2 : ℝ) + ((s / 2 : ℝ) : ℂ) * I

/-- The escaping sibling branch. -/
def w : ℂ := (3 / 2 : ℝ) - ((9 * s / 2 : ℝ) : ℂ) * I

/-- The correspondence `(w - c)^2 = z^3`, with no choice of branch. -/
def Branch (_c z x : ℂ) : Prop := (x - _c) ^ 2 = z ^ 3

/-- The escape radius `3√7`. -/
def R : ℝ := 3 * Real.sqrt 7

/-- A forward orbit of the correspondence. -/
def IsOrbit (u : ℕ → ℂ) : Prop := ∀ n, Branch c (u n) (u (n + 1))

lemma t_sq : t ^ 2 = c := by
  rw [Complex.ext_iff]
  constructor <;>
    simp [t, c, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [s_sq]

lemma tbar_sq : tbar ^ 2 = cbar := by
  rw [Complex.ext_iff]
  constructor <;>
    simp [tbar, cbar, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [s_sq]

lemma t_cube : t ^ 3 = -(((3 * s : ℝ)) : ℂ) * I := by
  have h : t ^ 3 = c * t := by rw [← t_sq]; ring
  rw [h, Complex.ext_iff]
  constructor <;>
    simp [c, t, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [s_sq]

lemma tbar_cube : tbar ^ 3 = (((3 * s : ℝ)) : ℂ) * I := by
  have h : tbar ^ 3 = cbar * tbar := by rw [← tbar_sq]; ring
  rw [h, Complex.ext_iff]
  constructor <;>
    simp [cbar, tbar, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [s_sq]

lemma sq_three : (((3 * s : ℝ) : ℂ) * I) ^ 2 = -27 := by
  have hs : (((3 * s : ℝ) : ℂ)) ^ 2 = 27 := by
    have h : (3 * s) ^ 2 = 27 := by nlinarith [s_sq]
    rw [← Complex.ofReal_pow, h]
    norm_num
  calc (((3 * s : ℝ) : ℂ) * I) ^ 2
      = (((3 * s : ℝ) : ℂ)) ^ 2 * I ^ 2 := by ring
    _ = 27 * (-1) := by rw [hs]; simp [pow_two, Complex.I_mul_I]
    _ = -27 := by norm_num

lemma cbar_sub_c : cbar - c = ((3 * s : ℝ) : ℂ) * I := by
  simp [cbar, c]; ring

lemma w_eq : w = 2 * c - cbar := by
  simp [w, c, cbar]; ring

lemma c_cube : c ^ 3 = -27 := by
  calc c ^ 3 = (t ^ 2) ^ 3 := by rw [← t_sq]
    _ = (t ^ 3) ^ 2 := by ring
    _ = (-(((3 * s : ℝ)) : ℂ) * I) ^ 2 := by rw [t_cube]
    _ = (((3 * s : ℝ) : ℂ) * I) ^ 2 := by ring
    _ = -27 := sq_three

lemma cbar_cube : cbar ^ 3 = -27 := by
  calc cbar ^ 3 = (tbar ^ 2) ^ 3 := by rw [← tbar_sq]
    _ = (tbar ^ 3) ^ 2 := by ring
    _ = (((3 * s : ℝ) : ℂ) * I) ^ 2 := by rw [tbar_cube]
    _ = -27 := sq_three

/-- The first step is forced: `0` maps only to `c`. -/
lemma branch_zero {x : ℂ} : Branch c 0 x ↔ x = c := by
  unfold Branch
  constructor
  · intro h
    have h' : (x - c) ^ 2 = 0 := by simpa using h
    have h2 : x - c = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h'
    exact sub_eq_zero.mp h2
  · intro h; subst h; simp

/-- The two children of `c`: the fixed point and the escaping sibling. -/
lemma branch_c {x : ℂ} : Branch c c x ↔ x = cbar ∨ x = w := by
  unfold Branch
  have hc : (cbar - c) ^ 2 = c ^ 3 := by rw [cbar_sub_c, sq_three, c_cube]
  rw [← hc, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right
      have hx : x = 2 * c - cbar := by linear_combination h
      rw [hx, ← w_eq]
  · rintro (h | h)
    · left; linear_combination h
    · right; rw [h, w_eq]; ring

/-- The two children of `cbar`: the same pair. -/
lemma branch_cbar {x : ℂ} : Branch c cbar x ↔ x = cbar ∨ x = w := by
  unfold Branch
  have hc : (cbar - c) ^ 2 = cbar ^ 3 := by rw [cbar_sub_c, sq_three, cbar_cube]
  rw [← hc, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right
      have hx : x = 2 * c - cbar := by linear_combination h
      rw [hx, ← w_eq]
  · rintro (h | h)
    · left; linear_combination h
    · right; rw [h, w_eq]; ring

/-- The escape radius exceeds `4`. -/
lemma four_le_R : 4 ≤ R := by
  unfold R
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num), Real.sqrt_nonneg 7]

lemma norm_c : ‖c‖ = 3 := by
  have h : Complex.normSq c = 9 := by
    simp [c, Complex.normSq]
    nlinarith [s_sq]
  have h2 : ‖c‖ ^ 2 = 9 := by rw [Complex.sq_norm, h]
  nlinarith [norm_nonneg c]

lemma normSq_w : Complex.normSq w = 63 := by
  simp [w, Complex.normSq]
  nlinarith [s_sq]

lemma norm_w : ‖w‖ = R := by
  have h2 : ‖w‖ ^ 2 = 63 := by rw [Complex.sq_norm, normSq_w]
  have hR : R ^ 2 = 63 := by
    unfold R
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
  have hR0 : 0 ≤ R := by unfold R; positivity
  nlinarith [norm_nonneg w, hR0]

/-- Escape lemma, quantitative form: above `R`, one step gains at least `1`. -/
lemma escape_bound {z x : ℂ} (hz : R ≤ ‖z‖) (h : Branch c z x) :
    2 * ‖z‖ - 3 ≤ ‖x‖ := by
  have hnorm : ‖x - c‖ ^ 2 = ‖z‖ ^ 3 := by
    have := congrArg (fun y : ℂ => ‖y‖) h
    simpa [Branch, norm_pow] using this
  have hx4 : 4 ≤ ‖z‖ := le_trans four_le_R hz
  have hsq : (2 * ‖z‖) ^ 2 ≤ ‖x - c‖ ^ 2 := by
    rw [hnorm]
    nlinarith [norm_nonneg z, hx4, sq_nonneg ‖z‖]
  have hle : 2 * ‖z‖ ≤ ‖x - c‖ := by
    have h1 : 0 ≤ 2 * ‖z‖ := by positivity
    have h2 : 0 ≤ ‖x - c‖ := norm_nonneg _
    have h3 := sq_le_sq.mp hsq
    simpa [abs_of_nonneg h1, abs_of_nonneg h2] using h3
  have htri : ‖x‖ ≥ ‖x - c‖ - ‖c‖ := by
    have h4 := norm_sub_norm_le (x - c) (-c)
    simpa [norm_neg] using h4
  linarith [hle, htri, norm_c]

lemma escape_step {z x : ℂ} (hz : R ≤ ‖z‖) (h : Branch c z x) :
    ‖z‖ < ‖x‖ ∧ R ≤ ‖x‖ := by
  have hb := escape_bound hz h
  have hlow : ‖z‖ < ‖x‖ := by nlinarith [hb, hz, four_le_R, norm_nonneg z]
  exact ⟨hlow, le_trans hz (le_of_lt hlow)⟩

lemma escape_increment {z x : ℂ} (hz : R ≤ ‖z‖) (h : Branch c z x) :
    ‖x‖ ≥ ‖z‖ + 1 := by
  have hb := escape_bound hz h
  nlinarith [hb, hz, four_le_R, norm_nonneg z]

/-- Once an orbit enters the escape region, its modulus grows by at least one per step. -/
lemma escape_orbit {u : ℕ → ℂ} (hu : IsOrbit u) {n : ℕ} (hn : R ≤ ‖u n‖) :
    ∀ m : ℕ, ‖u (n + m)‖ ≥ ‖u n‖ + m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      have hR : R ≤ ‖u (n + m)‖ := by
        have : (0 : ℝ) ≤ m := by positivity
        linarith
      have hinc : ‖u (n + m + 1)‖ ≥ ‖u (n + m)‖ + 1 := by
        have := escape_increment hR (hu (n + m))
        simpa [Nat.add_assoc] using this
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
      have hidx : ‖u (n + (m + 1))‖ = ‖u (n + m + 1)‖ := by rw [Nat.add_assoc]
      rw [hidx]
      linarith

/-- An orbit that enters the escape region is unbounded. -/
lemma not_bounded_of_hits {u : ℕ → ℂ} (hu : IsOrbit u) {n : ℕ}
    (hn : R ≤ ‖u n‖) : ¬ ∃ M : ℝ, ∀ k, ‖u k‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have h := escape_orbit hu hn m
  have hk := hM (n + m)
  have hpos : 0 ≤ ‖u n‖ := norm_nonneg _
  linarith

/-- **Uniqueness.** Every bounded forward orbit from `0` is `0 → c → cbar → cbar`. -/
theorem bounded_orbit {u : ℕ → ℂ} (h0 : u 0 = 0) (hu : IsOrbit u)
    (hbdd : ∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) :
    u 1 = c ∧ u 2 = cbar ∧ ∀ k, 2 ≤ k → u k = cbar := by
  have h1 : u 1 = c := by
    have := hu 0
    rw [h0] at this
    exact branch_zero.mp this
  have h2 : u 2 = cbar := by
    have hstep : Branch c (u 1) (u 2) := hu 1
    rw [h1] at hstep
    rcases branch_c.mp hstep with h | h
    · exact h
    · exfalso
      have hR : R ≤ ‖u 2‖ := by rw [h, norm_w]
      exact not_bounded_of_hits hu hR hbdd
  refine ⟨h1, h2, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h2
  | succ m hm ih =>
      have hstep : Branch c (u m) (u (m + 1)) := hu m
      rw [ih] at hstep
      rcases branch_cbar.mp hstep with h | h
      · exact h
      · exfalso
        have hR : R ≤ ‖u (m + 1)‖ := by rw [h, norm_w]
        exact not_bounded_of_hits hu hR hbdd

/-- A fixed postcritical point forces `c = 0`: the algebraic content of minimality. -/
lemma fixed_forces_zero (h : Branch c c c) : c = 0 := by
  have h3 : c ^ 3 = 0 := by
    have := h
    unfold Branch at this
    simpa using this.symm
  exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp h3


lemma c_ne_cbar : c ≠ cbar := by
  intro h
  have him : c.im = cbar.im := by rw [h]
  simp [c, cbar] at him
  nlinarith [s_sq]

lemma zero_ne_cbar : (0 : ℂ) ≠ cbar := by
  intro h
  have hnorm : ‖cbar‖ = 0 := by rw [← h]; simp
  have h3 : ‖cbar‖ = 3 := by
    have hsq : ‖cbar‖ ^ 2 = 9 := by
      have h : Complex.normSq cbar = 9 := by
        simp [cbar, Complex.normSq]
        nlinarith [s_sq]
      rw [Complex.sq_norm, h]
    nlinarith [norm_nonneg cbar]
  linarith

lemma norm_cbar : ‖cbar‖ = 3 := by
  have h : Complex.normSq cbar = 9 := by
    simp [cbar, Complex.normSq]
    nlinarith [s_sq]
  have h2 : ‖cbar‖ ^ 2 = 9 := by rw [Complex.sq_norm, h]
  nlinarith [norm_nonneg cbar]

/-- The explicit bounded orbit `0 → c → cbar → cbar → …`. -/
def ustar : ℕ → ℂ
  | 0 => 0
  | 1 => c
  | _ => cbar

lemma ustar_isOrbit : IsOrbit ustar := by
  intro n
  match n with
  | 0 => exact branch_zero.mpr rfl
  | 1 => exact branch_c.mpr (Or.inl rfl)
  | k + 2 =>
      have h1 : ustar (k + 2) = cbar := rfl
      have h2 : ustar (k + 2 + 1) = cbar := rfl
      rw [h1, h2]
      exact branch_cbar.mpr (Or.inl rfl)

lemma ustar_bdd : ∃ M : ℝ, ∀ k, ‖ustar k‖ ≤ M := by
  refine ⟨3, ?_⟩
  intro k
  match k with
  | 0 => simp [ustar]
  | 1 => simp [ustar, norm_c]
  | k + 2 => simp [ustar, norm_cbar]

/-- **The main theorem, packaged.** `c` is a Misiurewicz point: a bounded orbit from
`0` exists, it is unique, it is `0 → c → cbar → cbar`, and it is strictly
preperiodic. -/
theorem misiurewicz_point :
    (∃ u : ℕ → ℂ, u 0 = 0 ∧ IsOrbit u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M)) ∧
    (∀ u : ℕ → ℂ, u 0 = 0 → IsOrbit u →
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
        u 1 = c ∧ u 2 = cbar ∧ ∀ k, 2 ≤ k → u k = cbar) ∧
    c ≠ cbar ∧ (0 : ℂ) ≠ cbar := by
  refine ⟨⟨ustar, rfl, ustar_isOrbit, ustar_bdd⟩, ?_, c_ne_cbar, zero_ne_cbar⟩
  intro u h0 hu hbdd
  exact bounded_orbit h0 hu hbdd

/-- The Euler characteristic of the canonical orbifold `(2,3,3,∞)`. -/
lemma orbifold_chi : (1 : ℚ) + (1 / 2 - 1) + 2 * (1 / 3 - 1) = -5 / 6 := by
  norm_num

/-- **Proposition 3.1, (3,2) case.** A two-step preperiodic pattern `cc → a → a`
(with `a ≠ cc`) forces `a = ω cc` and `cc = (ω - 1)^2` for a cube root of unity
`ω`.  The two steps give `(a - cc)^2 = cc^3` and `(a - cc)^2 = a^3`, hence
`cc^3 = a^3`; then `a = ω cc` with `ω^3 = 1`, and substituting back gives
`cc = (ω - 1)^2`. -/
theorem two_step_ansatz {cc a : ℂ} (hca : Branch cc cc a) (haa : Branch cc a a)
    (hne : a ≠ cc) :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ a = ω * cc ∧ cc = (ω - 1) ^ 2 := by
  unfold Branch at hca haa
  have hc3a3 : cc ^ 3 = a ^ 3 := hca.symm.trans haa
  have hcc_ne : cc ≠ 0 := by
    intro h
    have ha0 : a ^ 3 = 0 := by
      rw [← hc3a3, h]
      norm_num
    have ha : a = 0 := (pow_eq_zero_iff (n := 3) (by norm_num)).mp ha0
    exact hne (by rw [h, ha])
  let ω : ℂ := a / cc
  refine ⟨ω, ?_, ?_, ?_⟩
  · dsimp [ω]
    rw [div_pow]
    have : a ^ 3 = cc ^ 3 := hc3a3.symm
    rw [this]
    exact div_self (pow_ne_zero 3 hcc_ne)
  · dsimp [ω]
    exact (div_mul_cancel₀ a hcc_ne).symm
  · have hω : a = ω * cc := by
      dsimp [ω]; exact (div_mul_cancel₀ a hcc_ne).symm
    have hstep : (ω * cc - cc) ^ 2 = cc ^ 3 := by
      rw [← hω]; exact hca
    have hf : (ω * cc - cc) ^ 2 = cc ^ 2 * (ω - 1) ^ 2 := by
      have hfac : ω * cc - cc = cc * (ω - 1) := by ring
      rw [hfac]; ring
    rw [hf] at hstep
    have hdiv : (ω - 1) ^ 2 = cc := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hcc_ne)
      calc cc ^ 2 * (ω - 1) ^ 2 = cc ^ 3 := hstep
        _ = cc ^ 2 * cc := by ring
    exact hdiv.symm

/-- The bounded forward orbit of the critical value `c`: it is `c → cbar → cbar`. -/
def vstar : ℕ → ℂ
  | 0 => c
  | _ => cbar

lemma vstar_isOrbit : IsOrbit vstar := by
  intro n
  match n with
  | 0 => exact branch_c.mpr (Or.inl rfl)
  | k + 1 => exact branch_cbar.mpr (Or.inl rfl)

lemma vstar_bdd : ∃ M : ℝ, ∀ k, ‖vstar k‖ ≤ M := by
  refine ⟨3, ?_⟩
  intro k
  match k with
  | 0 => simp [vstar, norm_c]
  | k + 1 => simp [vstar, norm_cbar]

/-- **Proposition 4.1, concrete part.** Every bounded forward orbit of the critical
value `c` stays in `{c, cbar}`. -/
theorem bounded_orbit_from_c {u : ℕ → ℂ} (h0 : u 0 = c) (hu : IsOrbit u)
    (hbdd : ∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) :
    ∀ k, u k = c ∨ u k = cbar := by
  intro k
  induction k with
  | zero => exact Or.inl h0
  | succ n ih =>
      have hstep : Branch c (u n) (u (n + 1)) := hu n
      rcases ih with hc | hcb
      · rw [hc] at hstep
        rcases branch_c.mp hstep with h | h
        · exact Or.inr h
        · exfalso
          have hR : R ≤ ‖u (n + 1)‖ := by rw [h, norm_w]
          exact not_bounded_of_hits hu hR hbdd
      · rw [hcb] at hstep
        rcases branch_cbar.mp hstep with h | h
        · exact Or.inr h
        · exfalso
          have hR : R ≤ ‖u (n + 1)‖ := by rw [h, norm_w]
          exact not_bounded_of_hits hu hR hbdd

/-- **Proposition 4.1.** The set of points on bounded forward orbits from the
critical value `c` is exactly `{c, cbar}`, so `c` has exactly two postcritical
points. -/
theorem postcritical_two :
    {x : ℂ | ∃ u : ℕ → ℂ, u 0 = c ∧ IsOrbit u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) ∧
      ∃ n, u n = x} = ({c, cbar} : Set ℂ) := by
  ext x
  constructor
  · rintro ⟨u, h0, hu, hbdd, n, hn⟩
    have hx := bounded_orbit_from_c h0 hu hbdd n
    rw [hn] at hx
    exact hx
  · intro hx
    rcases hx with hc | hcb
    · subst hc
      exact ⟨vstar, rfl, vstar_isOrbit, vstar_bdd, 0, rfl⟩
    · subst hcb
      exact ⟨vstar, rfl, vstar_isOrbit, vstar_bdd, 1, rfl⟩

/-- **Minimality, algebraic core (generalized).** For any parameter `cc`, a
fixed branch forces `cc = 0`.  This is the step `c = c + ζ^j c^{p/q}` of
Proposition 4.1, stated without choosing a branch. -/
lemma fixed_forces_zero_general {cc : ℂ} (h : Branch cc cc cc) : cc = 0 := by
  have h3 : cc ^ 3 = 0 := by
    have := h
    unfold Branch at this
    simpa using this.symm
  exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp h3

/-- A cube root of unity other than `1` satisfies `ω^2 + ω + 1 = 0`. -/
lemma cube_root_quadratic {ω : ℂ} (hω3 : ω ^ 3 = 1) (hωne : ω ≠ 1) :
    ω ^ 2 + ω + 1 = 0 := by
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hω3]; norm_num
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)

/-- The only real cube root of `1` is `1`. -/
lemma real_cube_eq_one {r : ℝ} (h : r ^ 3 = 1) : r = 1 := by
  have hfac : (r - 1) * (r ^ 2 + r + 1) = 0 := by
    calc (r - 1) * (r ^ 2 + r + 1) = r ^ 3 - 1 := by ring
      _ = 0 := by nlinarith [h]
  have hpos : 0 < r ^ 2 + r + 1 := by
    nlinarith [sq_nonneg (r + 1 / 2)]
  have hr : r - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
  linarith

/-- A real cube root of unity is `1`. -/
lemma real_cube_root_one {ω : ℂ} (hωim : ω.im = 0) (hω3 : ω ^ 3 = 1) : ω = 1 := by
  have hω : ω = (ω.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hωim]
  have hre3 : (ω.re : ℝ) ^ 3 = 1 := by
    apply Complex.ofReal_injective
    calc Complex.ofReal ((ω.re : ℝ) ^ 3) = (Complex.ofReal ω.re) ^ 3 := by simp
      _ = ω ^ 3 := by rw [← hω]
      _ = Complex.ofReal 1 := by simpa using hω3
  have hre1 : ω.re = 1 := real_cube_eq_one hre3
  rw [hω, hre1]
  norm_num

/-- **Proposition 3.1, "no real c".** No real parameter admits the two-step orbit
for `(3,2)`: a real `cc` with a two-step orbit would give `cc = (ω-1)^2 = -3ω`
for a non-trivial cube root `ω`, forcing `ω` real, hence `ω = 1`, a
contradiction. -/
theorem no_real_two_step {cc : ℂ} (hc_re : cc.im = 0) :
    ¬ ∃ a : ℂ, a ≠ cc ∧ Branch cc cc a ∧ Branch cc a a := by
  rintro ⟨a, hne, hca, haa⟩
  rcases two_step_ansatz hca haa hne with ⟨ω, hω3, haω, hcω⟩
  have hωne : ω ≠ 1 := by
    intro hω1
    have : a = cc := by rw [haω, hω1]; simp
    exact hne this
  have hωquad : ω ^ 2 + ω + 1 = 0 := cube_root_quadratic hω3 hωne
  have hc : cc = -3 * ω := by
    calc cc = (ω - 1) ^ 2 := hcω
      _ = ω ^ 2 - 2 * ω + 1 := by ring
      _ = (ω ^ 2 + ω + 1) - 3 * ω := by ring
      _ = -3 * ω := by rw [hωquad]; ring
  have hωim : ω.im = 0 := by
    have him : cc.im = (-3 * ω).im := by rw [hc]
    have hneg : (-3 * ω : ℂ).im = -3 * ω.im := by
      rw [show (-3 * ω : ℂ) = (↑(-3 : ℝ) : ℂ) * ω by norm_num]
      simp
    rw [him, hneg] at hc_re
    linarith
  have hω1 : ω = 1 := real_cube_root_one hωim hω3
  exact hωne hω1

/-! ## Family-wide minimality (Proposition 4.1) -/

/-- The general `(p,q)` unicritical correspondence `(x - c)^q = z^p`. -/
def BranchPQ (p q : ℕ) (c z x : ℂ) : Prop := (x - c) ^ q = z ^ p

/-- **Family-wide fixed-point lemma.** For any `p > 0`, a fixed branch forces
`c = 0`.  This is the step `c = c + ζ^j c^{p/q}` of Proposition 4.1, stated in the
branch-free form `(c - c)^q = c^p`, so no root of `c^{p/q}` is ever chosen. -/
lemma fixed_forces_zero_pq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℂ}
    (h : BranchPQ p q c c c) : c = 0 := by
  unfold BranchPQ at h
  have hzero : (0 : ℂ) ^ q = 0 := (pow_eq_zero_iff (by omega : q ≠ 0)).mpr rfl
  have h0 : c ^ p = 0 := by
    calc c ^ p = (c - c) ^ q := h.symm
      _ = (0 : ℂ) ^ q := by rw [sub_self]
      _ = 0 := hzero
  exact (pow_eq_zero_iff (by omega : p ≠ 0)).mp h0

/-- The critical value is the unique image of `0` (for `p > 0` and `q > 0`). -/
lemma branchPQ_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c x : ℂ} : BranchPQ p q c 0 x ↔ x = c := by
  unfold BranchPQ
  constructor
  · intro h
    have hzero : (0 : ℂ) ^ p = 0 := (pow_eq_zero_iff (by omega : p ≠ 0)).mpr rfl
    have h' : (x - c) ^ q = 0 := by
      rw [hzero] at h
      exact h
    have h2 : x - c = 0 := (pow_eq_zero_iff (by omega : q ≠ 0)).mp h'
    exact sub_eq_zero.mp h2
  · intro h
    rw [h]
    have hzq : (0 : ℂ) ^ q = 0 := (pow_eq_zero_iff (by omega : q ≠ 0)).mpr rfl
    have hzp : (0 : ℂ) ^ p = 0 := (pow_eq_zero_iff (by omega : p ≠ 0)).mpr rfl
    simp [BranchPQ, sub_self, hzq, hzp]

/-- A forward orbit of the correspondence at an arbitrary parameter `cc`. -/
def IsOrbitAt (cc : ℂ) (u : ℕ → ℂ) : Prop := ∀ n, Branch cc (u n) (u (n + 1))

/-- `0` maps only to `cc` (any parameter). -/
lemma branch_zero_general {cc x : ℂ} : Branch cc 0 x ↔ x = cc := by
  unfold Branch
  constructor
  · intro h
    have h' : (x - cc) ^ 2 = 0 := by simpa using h
    have h2 : x - cc = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h'
    exact sub_eq_zero.mp h2
  · intro h; subst h; simp

/-- **Proposition 4.1, minimality (algebraic reduction), (3,2).** If `cc` has a
bounded critical orbit and its postcritical set (the points on bounded forward
orbits of the critical value `cc`) has at most one point, then `cc = 0`; hence
the critical orbit is `0 → 0 → …`, periodic, and `cc` is not Misiurewicz.  So
a Misiurewicz point has at least two postcritical points. -/
theorem minimality_one_postcritical {cc : ℂ}
    (hb : ∃ u : ℕ → ℂ, u 0 = 0 ∧ IsOrbitAt cc u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M))
    (hsub : {x : ℂ | ∃ v : ℕ → ℂ, v 0 = cc ∧ IsOrbitAt cc v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} ⊆ ({cc} : Set ℂ)) :
    cc = 0 := by
  rcases hb with ⟨u, hu0, huorbit, hubdd⟩
  have h1 : u 1 = cc := by
    have h := huorbit 0
    rw [hu0] at h
    exact branch_zero_general.mp h
  let v : ℕ → ℂ := fun k => u (k + 1)
  have hv0 : v 0 = cc := by simp [v, h1]
  have hvorb : IsOrbitAt cc v := by
    intro n
    simpa [v] using huorbit (n + 1)
  have hvbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M := by
    rcases hubdd with ⟨M, hM⟩
    exact ⟨M, fun k => hM (k + 1)⟩
  have hv1_in : v 1 ∈ {x : ℂ | ∃ w : ℕ → ℂ, w 0 = cc ∧ IsOrbitAt cc w ∧
      (∃ M : ℝ, ∀ k, ‖w k‖ ≤ M) ∧ ∃ n, w n = x} := by
    exact ⟨v, hv0, hvorb, hvbdd, 1, rfl⟩
  have hv1_eq : v 1 = cc := hsub hv1_in
  have hfixed : Branch cc cc cc := by
    have hstep : Branch cc (v 0) (v 1) := hvorb 0
    simpa [hv0, hv1_eq] using hstep
  exact fixed_forces_zero_general hfixed

/-- **Proposition 3.1, general `(p,q)`, integer-power form.** A two-step preperiodic
pattern `cc → a → a` (with `a ≠ cc`) forces `a = ω cc` for `ω^p = 1` and
`cc^(p-q) = (ω-1)^q`.  No fractional power is used: the two steps give
`(a-cc)^q = cc^p` and `(a-cc)^q = a^p`, hence `cc^p = a^p`; writing `a = ω cc`
and raising to the `q`-th power yields the integer-power relation. -/
theorem two_step_ansatz_pq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : q < p)
    {cc a : ℂ} (hca : BranchPQ p q cc cc a) (haa : BranchPQ p q cc a a) (hne : a ≠ cc) :
    ∃ ω : ℂ, ω ^ p = 1 ∧ a = ω * cc ∧ cc ^ (p - q) = (ω - 1) ^ q := by
  unfold BranchPQ at hca haa
  have hp' : p ≠ 0 := by omega
  have hpa : cc ^ p = a ^ p := hca.symm.trans haa
  have hcc_ne : cc ≠ 0 := by
    intro h
    have ha0 : a ^ p = 0 := by
      rw [← hpa, h]
      exact (pow_eq_zero_iff hp').mpr rfl
    have ha : a = 0 := (pow_eq_zero_iff hp').mp ha0
    exact hne (by rw [h, ha])
  let ω : ℂ := a / cc
  refine ⟨ω, ?_, ?_, ?_⟩
  · dsimp [ω]
    rw [div_pow]
    have h : a ^ p = cc ^ p := hpa.symm
    rw [h]
    exact div_self (pow_ne_zero p hcc_ne)
  · dsimp [ω]
    exact (div_mul_cancel₀ a hcc_ne).symm
  · have hω : a = ω * cc := by dsimp [ω]; exact (div_mul_cancel₀ a hcc_ne).symm
    have hstep : (ω * cc - cc) ^ q = cc ^ p := by rw [← hω]; exact hca
    have hf : (ω * cc - cc) ^ q = cc ^ q * (ω - 1) ^ q := by
      have hfac : ω * cc - cc = cc * (ω - 1) := by ring
      rw [hfac, mul_pow]
    rw [hf] at hstep
    have hdiv : (ω - 1) ^ q = cc ^ (p - q) := by
      have hpow : cc ^ (p - q) * cc ^ q = cc ^ p := by
        rw [← pow_add]
        have hsum : p - q + q = p := by omega
        rw [hsum]
      apply mul_left_cancel₀ (pow_ne_zero q hcc_ne)
      calc cc ^ q * (ω - 1) ^ q = cc ^ p := hstep
        _ = cc ^ (p - q) * cc ^ q := hpow.symm
        _ = cc ^ q * cc ^ (p - q) := by ring
    exact hdiv.symm

/-- A forward orbit of the `(p,q)` correspondence at parameter `cc`. -/
def IsOrbitAtPQ (p q : ℕ) (cc : ℂ) (u : ℕ → ℂ) : Prop :=
  ∀ n, BranchPQ p q cc (u n) (u (n + 1))

/-- **Proposition 4.1, minimality (algebraic reduction), general `(p,q)`.** A
bounded critical orbit whose postcritical set has at most one point forces
`cc = 0`, so the critical orbit `0 → 0 → …` is periodic and `cc` is not
Misiurewicz.  Hence a Misiurewicz point has at least two postcritical points. -/
theorem minimality_pq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {cc : ℂ}
    (hb : ∃ u : ℕ → ℂ, u 0 = 0 ∧ IsOrbitAtPQ p q cc u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M))
    (hsub : {x : ℂ | ∃ v : ℕ → ℂ, v 0 = cc ∧ IsOrbitAtPQ p q cc v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} ⊆ ({cc} : Set ℂ)) :
    cc = 0 := by
  rcases hb with ⟨u, hu0, huorbit, hubdd⟩
  have h1 : u 1 = cc := by
    have h := huorbit 0
    rw [hu0] at h
    exact (branchPQ_zero hp hq).mp h
  let v : ℕ → ℂ := fun k => u (k + 1)
  have hv0 : v 0 = cc := by simp [v, h1]
  have hvorb : IsOrbitAtPQ p q cc v := by
    intro n
    simpa [v] using huorbit (n + 1)
  have hvbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M := by
    rcases hubdd with ⟨M, hM⟩
    exact ⟨M, fun k => hM (k + 1)⟩
  have hv1_in : v 1 ∈ {x : ℂ | ∃ w : ℕ → ℂ, w 0 = cc ∧ IsOrbitAtPQ p q cc w ∧
      (∃ M : ℝ, ∀ k, ‖w k‖ ≤ M) ∧ ∃ n, w n = x} := by
    exact ⟨v, hv0, hvorb, hvbdd, 1, rfl⟩
  have hv1_eq : v 1 = cc := hsub hv1_in
  have hfixed : BranchPQ p q cc cc cc := by
    have hstep : BranchPQ p q cc (v 0) (v 1) := hvorb 0
    simpa [hv0, hv1_eq] using hstep
  exact fixed_forces_zero_pq hp hq hfixed

/-- A bounded critical orbit from `0`. -/
def IsCriticalOrbit (p q : ℕ) (c : ℂ) (u : ℕ → ℂ) : Prop :=
  u 0 = 0 ∧ IsOrbitAtPQ p q c u ∧ (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M)

/-- Strict preperiodicity: the critical point `0` never returns. -/
def StrictlyPreperiodic (u : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → u n ≠ 0

/-- A Misiurewicz parameter: a bounded critical orbit exists and is strictly
preperiodic (Siqueira 2025b Def. 2.1, without the uniqueness clause). -/
def IsMisiurewicz (p q : ℕ) (c : ℂ) : Prop :=
  ∃ u : ℕ → ℂ, IsCriticalOrbit p q c u ∧ StrictlyPreperiodic u

/-- At `c = 0` the critical orbit is `0 → 0 → …`, periodic, so no critical orbit
is strictly preperiodic. -/
theorem zero_orbit_periodic (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (u : ℕ → ℂ)
    (hu : IsCriticalOrbit p q 0 u) : ¬ StrictlyPreperiodic u := by
  intro hsp
  have hu1 : u 1 = 0 := by
    have h := hu.2.1 0
    rw [hu.1] at h
    exact (branchPQ_zero hp hq).mp h
  exact (hsp 1 (by norm_num)) hu1

/-- **Proposition 4.1, family-wide minimality.** At a Misiurewicz parameter the
postcritical set is not contained in `{c}`; together with `c ∈ P_c` this means
there are at least two postcritical points. -/
theorem minimality_card {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℂ}
    (hmis : IsMisiurewicz p q c) :
    ¬ {x : ℂ | ∃ v : ℕ → ℂ, v 0 = c ∧ IsOrbitAtPQ p q c v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} ⊆ ({c} : Set ℂ) := by
  rcases hmis with ⟨u, hu, hsp⟩
  intro hsub
  have hc0 : c = 0 := by
    apply minimality_pq hp hq
    · exact ⟨u, hu.1, hu.2.1, hu.2.2⟩
    · exact hsub
  have hu0 : IsCriticalOrbit p q 0 u := by simpa [hc0] using hu
  exact (zero_orbit_periodic p q hp hq u hu0) hsp

/-- The principal square root `tbar` of `cbar` has norm `√3`. -/
lemma norm_tbar : ‖tbar‖ = Real.sqrt 3 := by
  have h : Complex.normSq tbar = 3 := by
    simp [tbar, Complex.normSq]
    nlinarith [s_sq]
  have hnn : 0 ≤ ‖tbar‖ := norm_nonneg tbar
  calc
    ‖tbar‖ = Real.sqrt (‖tbar‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnn]
    _ = Real.sqrt (Complex.normSq tbar) := by rw [Complex.sq_norm]
    _ = Real.sqrt 3 := by rw [h]

/-- **Theorem 3.3, first half.** The branch `z ↦ c + z^(3/2)` fixes `cbar`:
`c + cbar^(3/2) = cbar`, writing the cube-then-root value `cbar^(3/2)` as
`tbar^3`. -/
lemma branch_fixes_cbar : c + tbar ^ 3 = cbar := by
  rw [tbar_cube]
  rw [Complex.ext_iff]
  constructor <;>
    simp [c, cbar, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [s_sq]

/-- **Theorem 3.3, second half.** The multiplier at the fixed point `cbar` is
`(3/2) cbar^(1/2) = (3/2) tbar`, whose modulus is `3√3/2`. -/
lemma multiplier_norm : ‖((3 / 2 : ℝ) : ℂ) * tbar‖ = (3 * Real.sqrt 3) / 2 := by
  rw [norm_mul, norm_tbar]
  rw [Complex.norm_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))]
  ring_nf

/-- The multiplier exceeds `1`, so the fixed point is repelling. -/
lemma multiplier_gt_one : (3 * Real.sqrt 3) / 2 > 1 := by
  have h : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 3)
  nlinarith

/-- The fixed point `cbar` lies in the slit plane, so the principal square root
is holomorphic there. -/
lemma cbar_mem_slitPlane : cbar ∈ Complex.slitPlane := by
  change 0 < cbar.re ∨ cbar.im ≠ 0
  left
  have hre : cbar.re = (3 / 2 : ℝ) := by simp [cbar]
  rw [hre]
  norm_num

/-- The principal square root of `cbar` is `tbar`. -/
lemma sqrt_cbar : Complex.sqrt cbar = tbar := by
  have hnorm : ‖cbar‖ = 3 := norm_cbar
  have hre : cbar.re = (3 / 2 : ℝ) := by simp [cbar]
  have him0 : 0 ≤ cbar.im := by
    have h : cbar.im = 3 * s / 2 := by simp [cbar]
    rw [h]
    have hs0 : 0 ≤ s := by unfold s; exact Real.sqrt_nonneg (3 : ℝ)
    nlinarith
  rw [Complex.sqrt_eq_real_add_ite]
  rw [hnorm, hre]
  simp only [him0, if_true, one_mul]
  rw [Complex.ext_iff]
  constructor
  · have hre' : Real.sqrt (((3 : ℝ) + 3 / 2) / 2) = 3 / 2 := by
      have h : (3 / 2 : ℝ) ^ 2 = ((3 : ℝ) + 3 / 2) / 2 := by norm_num
      rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (3 / 2 : ℝ))]
    simpa [tbar] using hre'
  · have him' : Real.sqrt (((3 : ℝ) - 3 / 2) / 2) = s / 2 := by
      have h : (s / 2 : ℝ) ^ 2 = ((3 : ℝ) - 3 / 2) / 2 := by nlinarith [s_sq]
      have hs0 : 0 ≤ s / 2 := by
        have h0 : 0 ≤ s := by unfold s; exact Real.sqrt_nonneg (3 : ℝ)
        nlinarith
      rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg hs0]
    simpa [tbar] using him'

/-- `cbar^(-1/2) = tbar⁻¹`, the reciprocal of the principal square root. -/
lemma cbar_inv_half : cbar ^ (-1 / 2 : ℂ) = tbar⁻¹ := by
  have hhalf : cbar ^ (1 / 2 : ℂ) = tbar := by
    rw [show (1 / 2 : ℂ) = (2⁻¹ : ℂ) by norm_num]
    exact sqrt_cbar
  have hneg := Complex.cpow_neg cbar (1 / 2 : ℂ)
  rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by norm_num]
  rw [hneg, hhalf]

/-- The branch `z ↦ c + z^(3/2)`, as the principal branch `c + z · √z`. -/
noncomputable def branchMap (z : ℂ) : ℂ := c + z * Complex.sqrt z

/-- **Theorem 3.3, framing.** The branch map is holomorphic at the fixed point
`cbar` with derivative `(3/2) tbar`; this is the multiplier. -/
lemma branchMap_hasDerivAt :
    HasDerivAt branchMap (((3 / 2 : ℝ) : ℂ) * tbar) cbar := by
  have hsqrt : HasDerivAt Complex.sqrt (cbar ^ (-1 / 2 : ℂ) / 2) cbar :=
    Complex.hasDerivAt_sqrt cbar_mem_slitPlane
  have hid : HasDerivAt (fun z : ℂ => z) 1 cbar := hasDerivAt_id' (x := cbar)
  have hmul : HasDerivAt (fun z : ℂ => z * Complex.sqrt z)
      (1 * Complex.sqrt cbar + cbar * (cbar ^ (-1 / 2 : ℂ) / 2)) cbar :=
    hid.mul hsqrt
  have ht : tbar ≠ 0 := by
    intro h
    have hre : tbar.re = 0 := by simp [h]
    have hre' : tbar.re = (3 / 2 : ℝ) := by simp [tbar]
    linarith
  have hderiv : (1 : ℂ) * Complex.sqrt cbar + cbar * (cbar ^ (-1 / 2 : ℂ) / 2) =
      (3 : ℂ) / 2 * tbar := by
    rw [sqrt_cbar, cbar_inv_half, one_mul, ← tbar_sq]
    field_simp [ht]
    ring
  have hcoef : ((3 / 2 : ℝ) : ℂ) * tbar = (3 : ℂ) / 2 * tbar := by
    have hc : ((3 / 2 : ℝ) : ℂ) = (3 : ℂ) / 2 := by norm_num
    rw [hc]
  exact ((hmul.const_add c).congr_deriv hderiv).congr_deriv hcoef.symm

/-- **Theorem 3.3, fixed point.** The branch map fixes `cbar`: `branchMap cbar = cbar`. -/
lemma branchMap_fixes_cbar : branchMap cbar = cbar := by
  unfold branchMap
  rw [sqrt_cbar]
  have h : cbar * tbar = tbar ^ 3 := by rw [← tbar_sq]; ring
  rw [h]
  exact branch_fixes_cbar

/-- The multiplier of `f` at `z`: the derivative `f'(z)`. This is the standard
definition of the multiplier of a holomorphic map at a fixed point, so
``multiplier = derivative'' is not a separate theorem. -/
noncomputable def multiplier (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z

/-- `z` is a repelling fixed point of `f`: it is fixed and its multiplier has
modulus exceeding `1`. -/
def IsRepellingFixedPoint (f : ℂ → ℂ) (z : ℂ) : Prop :=
  f z = z ∧ 1 < ‖multiplier f z‖

/-- **Theorem 3.3.** `cbar` is a repelling fixed point of the branch: the branch
fixes it and the multiplier has modulus `3√3/2 > 1`. -/
theorem branchMap_repelling : IsRepellingFixedPoint branchMap cbar := by
  constructor
  · exact branchMap_fixes_cbar
  · have hd : deriv branchMap cbar = ((3 / 2 : ℝ) : ℂ) * tbar :=
      branchMap_hasDerivAt.deriv
    rw [multiplier, hd, multiplier_norm]
    exact multiplier_gt_one

/-! ## Converse two-step characterization, forced minimal orbit, uniqueness, and families -/

/-- **Proposition 3.1, converse (general `(p,q)`).** If `cc ≠ 0`, `ω^p = 1`,
`ω ≠ 1`, `a = ω * cc`, and `cc ^ (p - q) = (ω - 1) ^ q` (with `q ≤ p`), then
`BranchPQ p q cc cc a ∧ BranchPQ p q cc a a ∧ a ≠ cc`. -/
theorem two_step_ansatz_converse_pq {p q : ℕ} (hpq : q ≤ p)
    {cc a ω : ℂ} (hcc : cc ≠ 0) (hωp : ω ^ p = 1) (hω1 : ω ≠ 1)
    (ha : a = ω * cc) (hcω : cc ^ (p - q) = (ω - 1) ^ q) :
    BranchPQ p q cc cc a ∧ BranchPQ p q cc a a ∧ a ≠ cc := by
  have hsub : (a - cc) ^ q = cc ^ p := by
    have hfac : a - cc = cc * (ω - 1) := by rw [ha]; ring
    calc (a - cc) ^ q = (cc * (ω - 1)) ^ q := by rw [hfac]
      _ = cc ^ q * (ω - 1) ^ q := mul_pow cc (ω - 1) q
      _ = cc ^ q * cc ^ (p - q) := by rw [← hcω]
      _ = cc ^ (q + (p - q)) := (pow_add cc q (p - q)).symm
      _ = cc ^ p := by rw [Nat.add_sub_of_le hpq]
  have hap : a ^ p = cc ^ p := by
    rw [ha, mul_pow, hωp, one_mul]
  refine ⟨hsub, ?_, ?_⟩
  · unfold BranchPQ; rw [hsub, hap]
  · intro heq
    apply hω1
    apply mul_right_cancel₀ hcc
    calc ω * cc = a := ha.symm
      _ = cc := heq
      _ = 1 * cc := (one_mul cc).symm

/-- **Proposition 3.1(a), universal sibling coincidence.** Whenever `a = ω * cc`
with `ω ^ p = 1`, the correspondence image sets at `a` and `cc` coincide. -/
theorem branchPQ_coincide_of_two_step {p q : ℕ} {cc a ω x : ℂ}
    (hωp : ω ^ p = 1) (ha : a = ω * cc) :
    BranchPQ p q cc a x ↔ BranchPQ p q cc cc x := by
  unfold BranchPQ
  have hap : a ^ p = cc ^ p := by rw [ha, mul_pow, hωp, one_mul]
  rw [hap]

/-- **Proposition 3.1(b), algebraic multiplier identity.** -/
theorem two_step_multiplier_formula {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {cc a ω : ℂ} (hcc : cc ≠ 0) (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    (ha : a = ω * cc) (haa : BranchPQ p q cc a a) :
    ((p : ℂ) * a ^ (p - 1)) / ((q : ℂ) * (a - cc) ^ (q - 1)) =
      ((p : ℂ) / (q : ℂ)) * (1 - ω⁻¹) := by
  unfold BranchPQ at haa
  have ha0 : a ≠ 0 := by rw [ha]; exact mul_ne_zero hω0 hcc
  have hsub0 : a - cc ≠ 0 := by
    rw [ha]
    have hfac : ω * cc - cc = (ω - 1) * cc := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hω1) hcc
  have hap : a ^ (p - 1) * a = a ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hsubq : (a - cc) ^ (q - 1) * (a - cc) = (a - cc) ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  have h1 : a ^ (p - 1) / (a - cc) ^ (q - 1) = (a - cc) / a := by
    rw [div_eq_div_iff (pow_ne_zero (q - 1) hsub0) ha0]
    calc a ^ (p - 1) * a = a ^ p := hap
      _ = (a - cc) ^ q := haa.symm
      _ = (a - cc) ^ (q - 1) * (a - cc) := hsubq.symm
      _ = (a - cc) * (a - cc) ^ (q - 1) := by ring
  have h2 : (a - cc) / a = 1 - ω⁻¹ := by
    rw [ha]
    have hfac : (ω * cc - cc) / (ω * cc) = ((ω - 1) * cc) / (ω * cc) := by ring
    rw [hfac, mul_div_mul_right (ω - 1) ω hcc, sub_div, div_self hω0, one_div]
  calc ((p : ℂ) * a ^ (p - 1)) / ((q : ℂ) * (a - cc) ^ (q - 1))
      = ((p : ℂ) / (q : ℂ)) * (a ^ (p - 1) / (a - cc) ^ (q - 1)) := by
        rw [mul_div_mul_comm]
    _ = ((p : ℂ) / (q : ℂ)) * (1 - ω⁻¹) := by rw [h1, h2]

/-- **Lemma 4.1, first half (`c ∈ f_c(z) ↔ z = 0`).** -/
theorem branchPQ_self_iff_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {c z : ℂ} : BranchPQ p q c z c ↔ z = 0 := by
  unfold BranchPQ
  rw [sub_self, (pow_eq_zero_iff (by omega : q ≠ 0)).mpr rfl]
  exact ⟨fun h => (pow_eq_zero_iff (by omega : p ≠ 0)).mp h.symm,
         fun h => by rw [h, (pow_eq_zero_iff (by omega : p ≠ 0)).mpr rfl]⟩

/-- **Lemma 4.1, second half (forced two-step structure at minimal cardinality).** -/
theorem forced_two_step_of_two_postcritical {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {c a : ℂ} {u : ℕ → ℂ} (hu0 : u 0 = 0) (hu : IsOrbitAtPQ p q c u)
    (hsp : StrictlyPreperiodic u)
    (hsub : ∀ n : ℕ, 1 ≤ n → u n = c ∨ u n = a) :
    u 1 = c ∧ (∀ n : ℕ, 2 ≤ n → u n = a) ∧
      BranchPQ p q c c a ∧ BranchPQ p q c a a := by
  have hu1 : u 1 = c := by
    have h0 := hu 0
    rw [hu0] at h0
    exact (branchPQ_zero hp hq).mp h0
  have hall : ∀ n : ℕ, 2 ≤ n → u n = a := by
    intro n hn
    have hprev_pos : 0 < n - 1 := by omega
    have hprev_nz : u (n - 1) ≠ 0 := hsp (n - 1) hprev_pos
    have hstep : BranchPQ p q c (u (n - 1)) (u n) := by
      have hidx : n - 1 + 1 = n := by omega
      simpa [hidx] using hu (n - 1)
    have hnc : u n ≠ c := by
      intro huc
      rw [huc] at hstep
      exact hprev_nz ((branchPQ_self_iff_zero hp hq).mp hstep)
    rcases hsub n (by omega) with h | h
    · exact False.elim (hnc h)
    · exact h
  have hu2 : u 2 = a := hall 2 (by norm_num)
  have hu3 : u 3 = a := hall 3 (by norm_num)
  have hca : BranchPQ p q c c a := by
    have h := hu 1
    simpa [hu1, hu2] using h
  have haa : BranchPQ p q c a a := by
    have h := hu 2
    simpa [hu2, hu3] using h
  exact ⟨hu1, hall, hca, haa⟩

/-- **Proposition 4.2, `c ∈ P_c^b`.** -/
theorem mem_postcritical_self {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℂ}
    (hb : ∃ u : ℕ → ℂ, IsCriticalOrbit p q c u) :
    c ∈ {x : ℂ | ∃ v : ℕ → ℂ, v 0 = c ∧ IsOrbitAtPQ p q c v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} := by
  rcases hb with ⟨u, hu0, huorb, M, hM⟩
  have hu1 : u 1 = c := by
    have h := huorb 0
    rw [hu0] at h
    exact (branchPQ_zero hp hq).mp h
  refine ⟨fun k => u (k + 1), hu1, fun n => huorb (n + 1), ⟨M, fun k => hM (k + 1)⟩, 0, hu1⟩

/-- **Proposition 4.2, at least two postcritical points.** -/
theorem exists_second_postcritical {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {c : ℂ}
    (hmis : IsMisiurewicz p q c) :
    c ∈ {x : ℂ | ∃ v : ℕ → ℂ, v 0 = c ∧ IsOrbitAtPQ p q c v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x} ∧
    ∃ a ∈ {x : ℂ | ∃ v : ℕ → ℂ, v 0 = c ∧ IsOrbitAtPQ p q c v ∧
      (∃ M : ℝ, ∀ k, ‖v k‖ ≤ M) ∧ ∃ n, v n = x}, a ≠ c := by
  rcases hmis with ⟨u, hu, hsp⟩
  refine ⟨mem_postcritical_self hp hq ⟨u, hu⟩, ?_⟩
  by_contra hno
  push_neg at hno
  apply minimality_card hp hq ⟨u, hu, hsp⟩
  intro x hx
  exact Set.mem_singleton_iff.mpr (hno x hx)

/-- Any nontrivial cube root of unity `ω` satisfies `(ω - 1)^2 = c` or
`(ω - 1)^2 = cbar`. -/
lemma cube_root_sq_sub_one_eq {ω : ℂ} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1) :
    (ω - 1) ^ 2 = c ∨ (ω - 1) ^ 2 = cbar := by
  have hquad : ω ^ 2 + ω + 1 = 0 := cube_root_quadratic hω3 hω1
  have hsq : (ω - 1) ^ 2 = -3 * ω := by
    calc (ω - 1) ^ 2 = (ω ^ 2 + ω + 1) - 3 * ω := by ring
      _ = -3 * ω := by rw [hquad]; ring
  have hsum : c + cbar = 3 := by
    rw [Complex.ext_iff]; constructor <;> simp [c, cbar] <;> ring
  have hprod : c * cbar = 9 := by
    rw [Complex.ext_iff]
    constructor <;> simp [c, cbar, Complex.mul_re, Complex.mul_im] <;> nlinarith [s_sq]
  have hfac : ((ω - 1) ^ 2 - c) * ((ω - 1) ^ 2 - cbar) = 0 := by
    calc ((ω - 1) ^ 2 - c) * ((ω - 1) ^ 2 - cbar)
        = (-3 * ω - c) * (-3 * ω - cbar) := by rw [hsq]
      _ = 9 * ω ^ 2 + 3 * (c + cbar) * ω + c * cbar := by ring
      _ = 9 * ω ^ 2 + 3 * 3 * ω + 9 := by rw [hsum, hprod]
      _ = 9 * (ω ^ 2 + ω + 1) := by ring
      _ = 0 := by rw [hquad]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- **Corollary 4.3 (Uniqueness of minimal Misiurewicz parameters for `(3,2)`).** -/
theorem unique_minimal_misiurewicz_32 {cc a : ℂ} {u : ℕ → ℂ}
    (hu0 : u 0 = 0) (hu : IsOrbitAtPQ 3 2 cc u) (hsp : StrictlyPreperiodic u)
    (hne : a ≠ cc) (hsub : ∀ n : ℕ, 1 ≤ n → u n = cc ∨ u n = a) :
    cc = c ∨ cc = cbar := by
  obtain ⟨_, _, hca, haa⟩ :=
    forced_two_step_of_two_postcritical (by norm_num) (by norm_num) hu0 hu hsp hsub
  have hca' : Branch cc cc a := hca
  have haa' : Branch cc a a := haa
  rcases two_step_ansatz hca' haa' hne with ⟨ω, hω3, haω, hcω⟩
  have hω1 : ω ≠ 1 := by
    intro h1
    apply hne
    rw [haω, h1, one_mul]
  rw [hcω]
  exact cube_root_sq_sub_one_eq hω3 hω1

/-- **Theorem 3.3, polar form.** The multiplier `(3/2) tbar` at `cbar` equals
`(3√3/2) exp(iπ/6)`. -/
theorem multiplier_polar :
    ((3 / 2 : ℝ) : ℂ) * tbar =
      ((3 * s / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 6 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_six]
  have hsin : Complex.sin ((Real.pi / 6 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_six]
  rw [hcos, hsin]
  unfold tbar s
  rw [Complex.ext_iff]
  constructor <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- **Theorem 5.2(i), algebraic orbit for odd `q = 2k + 1`.** -/
theorem odd_family_two_step (k : ℕ) :
    let q := 2 * k + 1
    let cc : ℂ := -((2 : ℂ) ^ q)
    let a : ℂ := (2 : ℂ) ^ q
    BranchPQ (q + 1) q cc 0 cc ∧
      BranchPQ (q + 1) q cc cc a ∧
      BranchPQ (q + 1) q cc a a ∧
      a ≠ cc := by
  intro q cc a
  have hq : 0 < q := by omega
  have hp : 0 < q + 1 := by omega
  have hcc : cc ≠ 0 := neg_ne_zero.mpr (pow_ne_zero q (by norm_num))
  have hωp : (-1 : ℂ) ^ (q + 1) = 1 := by
    have heven : Even (q + 1) := ⟨k + 1, by omega⟩
    exact heven.neg_one_pow
  have hω1 : (-1 : ℂ) ≠ 1 := by norm_num
  have ha : a = (-1 : ℂ) * cc := by dsimp [a, cc]; ring
  have hcω : cc ^ ((q + 1) - q) = ((-1 : ℂ) - 1) ^ q := by
    have hsub : (q + 1) - q = 1 := by omega
    rw [hsub, pow_one]
    dsimp [cc]
    have hodd : Odd q := ⟨k, rfl⟩
    have hneg2 : ((-1 : ℂ) - 1) = -(2 : ℂ) := by norm_num
    rw [hneg2, hodd.neg_pow]
  obtain ⟨hca, haa, hne⟩ :=
    two_step_ansatz_converse_pq (by omega) hcc hωp hω1 ha hcω
  exact ⟨(branchPQ_zero hp hq).mpr rfl, hca, haa, hne⟩

/-- **Theorem 5.2, reduced orbifold hyperbolicity.** -/
theorem family_orbifold_chi_le (q : ℕ) (hq : 2 ≤ q) :
    (1 : ℝ) + (1 / (q : ℝ) - 1) + 2 * (1 / ((q : ℝ) + 1) - 1) ≤ -5 / 6 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
  have h2 : 1 / ((q : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- **Proposition 5.3, root distinctness across `ω₁, ω₂ ∈ μ_p*`.** -/
theorem two_step_q2_omega_unique {ω₁ ω₂ : ℂ}
    (h1 : ‖ω₁‖ = 1) (h2 : ‖ω₂‖ = 1) (hne1 : ω₁ ≠ 1)
    (hsq : (ω₁ - 1) ^ 2 = (ω₂ - 1) ^ 2) : ω₁ = ω₂ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · linear_combination h
  · exfalso
    apply hne1
    have hsum : ω₁ + ω₂ = 2 := by linear_combination h
    have hre_sum : ω₁.re + ω₂.re = 2 := by
      have := congrArg Complex.re hsum
      simpa using this
    have hn1 : ω₁.re * ω₁.re + ω₁.im * ω₁.im = 1 := by
      have hsq1 : ‖ω₁‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq1
      exact hsq1
    have hn2 : ω₂.re * ω₂.re + ω₂.im * ω₂.im = 1 := by
      have hsq2 : ‖ω₂‖ ^ 2 = 1 := by rw [h2]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq2
      exact hsq2
    have hre1 : ω₁.re = 1 := by
      nlinarith [sq_nonneg (ω₁.re - 1), sq_nonneg (ω₂.re - 1),
                 sq_nonneg ω₁.im, sq_nonneg ω₂.im]
    have him1 : ω₁.im = 0 := by
      have him_sq : ω₁.im ^ 2 = 0 := by nlinarith [hre1, hn1]
      exact pow_eq_zero_iff (by norm_num) |>.mp him_sq
    rw [Complex.ext_iff]
    exact ⟨by simpa using hre1, by simpa using him1⟩

/-! ## Axiom audit -/

#print axioms Glynn.t_sq
#print axioms Glynn.tbar_sq
#print axioms Glynn.t_cube
#print axioms Glynn.tbar_cube
#print axioms Glynn.c_cube
#print axioms Glynn.cbar_cube
#print axioms Glynn.branch_zero
#print axioms Glynn.branch_c
#print axioms Glynn.branch_cbar
#print axioms Glynn.norm_c
#print axioms Glynn.norm_w
#print axioms Glynn.escape_step
#print axioms Glynn.escape_increment
#print axioms Glynn.escape_orbit
#print axioms Glynn.not_bounded_of_hits
#print axioms Glynn.norm_cbar
#print axioms Glynn.ustar_isOrbit
#print axioms Glynn.ustar_bdd
#print axioms Glynn.bounded_orbit
#print axioms Glynn.fixed_forces_zero
#print axioms Glynn.c_ne_cbar
#print axioms Glynn.zero_ne_cbar
#print axioms Glynn.misiurewicz_point
#print axioms Glynn.orbifold_chi
#print axioms Glynn.two_step_ansatz
#print axioms Glynn.bounded_orbit_from_c
#print axioms Glynn.postcritical_two
#print axioms Glynn.fixed_forces_zero_general
#print axioms Glynn.no_real_two_step
#print axioms Glynn.fixed_forces_zero_pq
#print axioms Glynn.branchPQ_zero
#print axioms Glynn.minimality_one_postcritical
#print axioms Glynn.two_step_ansatz_pq
#print axioms Glynn.minimality_pq
#print axioms Glynn.zero_orbit_periodic
#print axioms Glynn.minimality_card
#print axioms Glynn.norm_tbar
#print axioms Glynn.branch_fixes_cbar
#print axioms Glynn.multiplier_norm
#print axioms Glynn.multiplier_gt_one
#print axioms Glynn.cbar_mem_slitPlane
#print axioms Glynn.sqrt_cbar
#print axioms Glynn.cbar_inv_half
#print axioms Glynn.branchMap_hasDerivAt
#print axioms Glynn.branchMap_fixes_cbar
#print axioms Glynn.branchMap_repelling
#print axioms Glynn.s_sq
#print axioms Glynn.sq_three
#print axioms Glynn.cbar_sub_c
#print axioms Glynn.w_eq
#print axioms Glynn.four_le_R
#print axioms Glynn.normSq_w
#print axioms Glynn.escape_bound
#print axioms Glynn.vstar_isOrbit
#print axioms Glynn.vstar_bdd
#print axioms Glynn.cube_root_quadratic
#print axioms Glynn.real_cube_eq_one
#print axioms Glynn.real_cube_root_one
#print axioms Glynn.branch_zero_general
#print axioms Glynn.two_step_ansatz_converse_pq
#print axioms Glynn.branchPQ_coincide_of_two_step
#print axioms Glynn.two_step_multiplier_formula
#print axioms Glynn.branchPQ_self_iff_zero
#print axioms Glynn.forced_two_step_of_two_postcritical
#print axioms Glynn.mem_postcritical_self
#print axioms Glynn.exists_second_postcritical
#print axioms Glynn.cube_root_sq_sub_one_eq
#print axioms Glynn.unique_minimal_misiurewicz_32
#print axioms Glynn.multiplier_polar
#print axioms Glynn.odd_family_two_step
#print axioms Glynn.family_orbifold_chi_le
#print axioms Glynn.two_step_q2_omega_unique

end Glynn
