import Mathlib

/-!
# Cyclotomic norm inputs for the prime lemma

This file formalizes the arithmetic core of the cyclotomic-prime lemma:

* `Φ_d(1) = 1` when `d` is not a prime power;
* `Φ_{p^{k+1}}(1) = p`;
* the norm of `ζ - 1` is `Φ_d(1)`;
* hence the norm of `ζ - 1` is `1` in the non-prime-power case and `p` in the
  prime-power case;
* two primitive `p`-th roots have associated `ζ - 1`.

The remaining ideal-valuation step (turning the norm into
`v_P(η - 1) < v_P(p)`) is not formalized here; see the research note
`CYCLOTOMIC-PRIME-LEAN-2026-12-09.md`.
-/

namespace Transversality

open Polynomial

/-- `Φ_d(1) = 1` if `d` is not a prime power. -/
theorem eval_one_cyclotomic_not_prime_pow {d : ℕ}
    (hd : ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ, p ^ k ≠ d) :
    eval 1 (cyclotomic d ℤ) = 1 :=
  Polynomial.eval_one_cyclotomic_not_prime_pow hd

/-- `Φ_{p^{k+1}}(1) = p`. -/
theorem eval_one_cyclotomic_prime_pow (p k : ℕ) [Fact (Nat.Prime p)] :
    eval 1 (cyclotomic (p ^ (k + 1)) ℤ) = (p : ℤ) :=
  Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) k

/-- The norm of `ζ - 1` is `Φ_d(1)`, coerced to `K`. -/
theorem norm_sub_one_eq_eval {n : ℕ} [NeZero n] {K L : Type*}
    [Field K] [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) [IsCyclotomicExtension {n} K L]
    (h : 2 < n) (hirr : Irreducible (cyclotomic n K)) :
    Algebra.norm K (ζ - 1) = ((eval 1 (cyclotomic n ℤ) : ℤ) : K) :=
  hζ.sub_one_norm_eq_eval_cyclotomic h hirr

/-- If `d > 2` is not a prime power, the norm of `ζ - 1` is `1`. -/
theorem norm_sub_one_eq_one_of_not_prime_pow {d : ℕ} [NeZero d] {K L : Type*}
    [Field K] [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ d) [IsCyclotomicExtension {d} K L]
    (hd2 : 2 < d) (hirr : Irreducible (cyclotomic d K))
    (hd : ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ, p ^ k ≠ d) :
    Algebra.norm K (ζ - 1) = 1 := by
  rw [norm_sub_one_eq_eval hζ hd2 hirr]
  rw [Polynomial.eval_one_cyclotomic_not_prime_pow (R := ℤ) hd]
  norm_num

/-- If `d = p^{k+1}` and `d > 2`, the norm of `ζ - 1` is `p`. -/
theorem norm_sub_one_eq_prime_of_prime_pow {p k : ℕ} [Fact (Nat.Prime p)]
    {K L : Type*} [Field K] [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) [IsCyclotomicExtension {p ^ (k + 1)} K L]
    (hd2 : 2 < p ^ (k + 1)) (hirr : Irreducible (cyclotomic (p ^ (k + 1)) K)) :
    Algebra.norm K (ζ - 1) = (p : K) := by
  rw [norm_sub_one_eq_eval hζ hd2 hirr]
  rw [Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) k]
  norm_num

/-- Two primitive `p`-th roots of unity have associated `ζ - 1` in the ring of
integers. -/
theorem associated_sub_one_of_primitiveRoots {p : ℕ} [NeZero p] {K : Type*}
    [Field K] [NumberField K] {ζ η : K}
    (hζ : IsPrimitiveRoot ζ p) (hη : IsPrimitiveRoot η p) :
    Associated (hζ.toInteger - 1) (hη.toInteger - 1) :=
  IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hζ hη

end Transversality
