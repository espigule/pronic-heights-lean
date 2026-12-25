import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact algebra at the integer and Tribonacci endpoints

This module checks the algebra used in the manuscript's integer witness,
square-height threshold, and repeated-block Tribonacci construction.
The repeated-block identity is proved for every natural repetition count.
It does not formalize analytic continuation, root-set topology, or the
certificate-dependent return-cover assertions.
-/

namespace ArithmeticTopology.EndpointAlgebra

open scoped Polynomial

section Field

variable {K : Type*} [Field K]

/-- Numerator identity behind the integer double-zero witness. -/
theorem integer_witness_numerator (p z : K) :
    (1 - p * z) ^ 2 =
      (1 - (2 * p - 1) * z) * (1 - z) + (p - 1) ^ 2 * z ^ 2 := by
  ring

/-- Rational form of the integer witness, with its denominator hypothesis. -/
theorem integer_witness_expansion (p z : K) (hz : 1 - z ≠ 0) :
    (1 - p * z) ^ 2 / (1 - z) =
      1 - (2 * p - 1) * z + (p - 1) ^ 2 * z ^ 2 / (1 - z) := by
  field_simp [hz]
  ring

/-- Vanishing of a squared polynomial and its formal derivative. -/
theorem square_has_double_root (p : K[X]) (z : K) (hz : p.eval z = 0) :
    (p ^ 2).eval z = 0 ∧ (Polynomial.derivative (p ^ 2)).eval z = 0 := by
  simp [Polynomial.derivative_sq, hz]

/-- The integer witness numerator has a double root at the reciprocal. -/
theorem integer_witness_double_root (p : K) (hp : p ≠ 0) :
    (((1 : K[X]) - Polynomial.C p * Polynomial.X) ^ 2).eval p⁻¹ = 0 ∧
    (Polynomial.derivative
      (((1 : K[X]) - Polynomial.C p * Polynomial.X) ^ 2)).eval p⁻¹ = 0 := by
  apply square_has_double_root
  simp [hp]

/-- The reciprocal Tribonacci polynomial. -/
def reciprocalTribonacci (z : K) : K := 1 - z - z ^ 2 - z ^ 3

/-- Numerator identity for the eventual-periodic five-symbol witness. -/
theorem tribonacci_witness_numerator (z : K) :
    reciprocalTribonacci z ^ 2 =
      (1 - 2 * z - z ^ 2 + z ^ 3) * (1 - z ^ 3) +
        z ^ 4 + z ^ 5 + 2 * z ^ 6 := by
  unfold reciprocalTribonacci
  ring

/-- Rational form of the eventual-periodic five-symbol witness. -/
theorem tribonacci_witness_expansion (z : K) (hz : 1 - z ^ 3 ≠ 0) :
    reciprocalTribonacci z ^ 2 / (1 - z ^ 3) =
      1 - 2 * z - z ^ 2 + z ^ 3 +
        (z ^ 4 + z ^ 5 + 2 * z ^ 6) / (1 - z ^ 3) := by
  unfold reciprocalTribonacci
  field_simp [hz]
  ring

/-- The Tribonacci polynomial in the exterior coordinate. -/
def tribonacci (x : K) : K := x ^ 3 - x ^ 2 - x - 1

/-- Reversing the Tribonacci polynomial exchanges its reciprocal roots. -/
theorem tribonacci_reciprocal (x : K) (hx : x ≠ 0) :
    x ^ 3 * reciprocalTribonacci x⁻¹ = tribonacci x := by
  unfold reciprocalTribonacci tribonacci
  field_simp [hx]
  ring

theorem tribonacci_root_reciprocal (x : K) (hx : x ≠ 0)
    (hroot : tribonacci x = 0) : reciprocalTribonacci x⁻¹ = 0 := by
  have h := tribonacci_reciprocal x hx
  rw [hroot] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hx)

/-- The five-symbol witness numerator has a formal double root. -/
theorem tribonacci_witness_double_root (z : K)
    (hz : reciprocalTribonacci z = 0) :
    (((1 : K[X]) - Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3) ^ 2).eval z = 0 ∧
    (Polynomial.derivative
      (((1 : K[X]) - Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3) ^ 2)).eval z = 0 := by
  apply square_has_double_root
  simpa [reciprocalTribonacci] using hz

/-- Remainder after the prefix a = (2,1,-1). -/
def tribonacciSeed (x : K) : K := x ^ 3 - 2 * x ^ 2 - x + 1

/-- One digit of the remainder recursion used in the manuscript. -/
def digitRemainderStep (x d remainder : K) : K := x * remainder - d

/-- The seed is the actual action of the three prefix digits on the initial remainder 1. -/
theorem tribonacci_prefix_digit_action (x : K) :
    digitRemainderStep x (-1)
      (digitRemainderStep x 1 (digitRemainderStep x 2 1)) = tribonacciSeed x := by
  unfold digitRemainderStep tribonacciSeed
  ring

/-- The affine block action is the actual action of the three periodic digits. -/
theorem tribonacci_block_digit_action (x remainder : K) :
    digitRemainderStep x (-2)
      (digitRemainderStep x (-1) (digitRemainderStep x (-1) remainder)) =
      x ^ 3 * remainder + (x ^ 2 + x + 2) := by
  unfold digitRemainderStep
  ring

/-- Fixed remainder of the block b = (-1,-1,-2). -/
def tribonacciFixed (x : K) : K := -(x ^ 2 + x + 2) / (x ^ 3 - 1)

/-- The squared defect separating the prefix remainder from the fixed point. -/
def tribonacciDefect (x : K) : K := tribonacci x ^ 2 / (x ^ 3 - 1)

theorem tribonacci_fixed_identity (x : K) (hx : x ^ 3 - 1 ≠ 0) :
    x ^ 3 * tribonacciFixed x + (x ^ 2 + x + 2) = tribonacciFixed x := by
  unfold tribonacciFixed
  field_simp [hx]
  ring

theorem tribonacci_seed_defect (x : K) (hx : x ^ 3 - 1 ≠ 0) :
    tribonacciSeed x = tribonacciFixed x + tribonacciDefect x := by
  unfold tribonacciSeed tribonacciFixed tribonacciDefect tribonacci
  field_simp [hx]
  ring

/-- Remainder after the prefix a and m copies of block b. -/
def tribonacciRemainder (x : K) : ℕ → K
  | 0 => tribonacciSeed x
  | m + 1 => x ^ 3 * tribonacciRemainder x m + (x ^ 2 + x + 2)

/-- Universal centered remainder identity, including all repetition counts. -/
theorem tribonacci_centered_remainder (x : K) (hx : x ^ 3 - 1 ≠ 0) (m : ℕ) :
    tribonacciRemainder x m =
      tribonacciFixed x + x ^ (3 * m) * tribonacciDefect x := by
  induction m with
  | zero => simpa [tribonacciRemainder] using tribonacci_seed_defect x hx
  | succ m ih =>
      change x ^ 3 * tribonacciRemainder x m + (x ^ 2 + x + 2) =
        tribonacciFixed x + x ^ (3 * (m + 1)) * tribonacciDefect x
      rw [ih, Nat.mul_add, Nat.mul_one, pow_add]
      calc
        x ^ 3 * (tribonacciFixed x + x ^ (3 * m) * tribonacciDefect x) +
            (x ^ 2 + x + 2) =
          (x ^ 3 * tribonacciFixed x + (x ^ 2 + x + 2)) +
            (x ^ (3 * m) * x ^ 3) * tribonacciDefect x := by ring
        _ = _ := by rw [tribonacci_fixed_identity x hx]

/-- At a Tribonacci root, every repeated block stays at the fixed remainder. -/
theorem tribonacci_endpoint_remainder (x : K) (hx : x ^ 3 - 1 ≠ 0)
    (hroot : tribonacci x = 0) (m : ℕ) :
    tribonacciRemainder x m = tribonacciFixed x := by
  rw [tribonacci_centered_remainder x hx m]
  simp [tribonacciDefect, hroot]

/-- Exact factorization about any chosen Tribonacci root. -/
theorem tribonacci_root_factorization (x r : K) (hr : tribonacci r = 0) :
    tribonacci x = (x - r) * (x ^ 2 + (r - 1) * x + r ^ 2 - r - 1) := by
  calc
    tribonacci x =
        (x - r) * (x ^ 2 + (r - 1) * x + r ^ 2 - r - 1) + tribonacci r := by
      unfold tribonacci
      ring
    _ = _ := by rw [hr, add_zero]

end Field

/-- A squared polynomial divided by a nonvanishing polynomial has zero value and zero derivative. -/
theorem squared_quotient_double_zero (p q : ℂ[X]) (z : ℂ)
    (hp : p.eval z = 0) (hq : q.eval z ≠ 0) :
    p.eval z ^ 2 / q.eval z = 0 ∧
    HasDerivAt (fun w : ℂ => p.eval w ^ 2 / q.eval w) 0 z := by
  constructor
  · simp [hp]
  · simpa [hp] using ((p.hasDerivAt z).pow 2).div (q.hasDerivAt z) hq

/-- The integer rational witness has a zero and zero complex derivative. -/
theorem integer_rational_double_zero (p : ℂ) (hp : p ≠ 0)
    (hden : 1 - p⁻¹ ≠ 0) :
    (1 - p * p⁻¹) ^ 2 / (1 - p⁻¹) = 0 ∧
    HasDerivAt (fun z : ℂ => (1 - p * z) ^ 2 / (1 - z)) 0 p⁻¹ := by
  let P : ℂ[X] := 1 - Polynomial.C p * Polynomial.X
  let Q : ℂ[X] := 1 - Polynomial.X
  have heP (w : ℂ) : P.eval w = 1 - p * w := by simp [P]
  have heQ (w : ℂ) : Q.eval w = 1 - w := by simp [Q]
  have h := squared_quotient_double_zero P Q p⁻¹
    (by rw [heP]; simp [hp]) (by rw [heQ]; exact hden)
  simpa only [heP, heQ] using h

/-- The eventual-periodic five-symbol witness has a zero and zero complex derivative. -/
theorem tribonacci_rational_double_zero (z : ℂ)
    (hroot : reciprocalTribonacci z = 0) (hden : 1 - z ^ 3 ≠ 0) :
    reciprocalTribonacci z ^ 2 / (1 - z ^ 3) = 0 ∧
    HasDerivAt (fun w : ℂ => reciprocalTribonacci w ^ 2 / (1 - w ^ 3)) 0 z := by
  let P : ℂ[X] := 1 - Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3
  let Q : ℂ[X] := 1 - Polynomial.X ^ 3
  have heP (w : ℂ) : P.eval w = reciprocalTribonacci w := by
    simp [P, reciprocalTribonacci]
  have heQ (w : ℂ) : Q.eval w = 1 - w ^ 3 := by simp [Q]
  have h := squared_quotient_double_zero P Q z
    (by rw [heP]; exact hroot) (by rw [heQ]; exact hden)
  simpa only [heP, heQ] using h

/-- Exact threshold for the initial digit of the extremal square-height witness. -/
theorem square_height_digit_threshold (q : ℤ) (hq : 0 ≤ q) :
    2 * q + 1 ≤ q ^ 2 ↔ 3 ≤ q := by
  constructor
  · intro h
    by_contra hn
    have hu : q ≤ 2 := by omega
    have hp : q * (2 - q) ≥ 0 := mul_nonneg hq (by omega)
    nlinarith
  · intro h
    have hp : 0 ≤ (q - 3) * (q + 1) := mul_nonneg (by omega) (by omega)
    nlinarith

/-- Coefficient room at the connected-height integer witness. -/
theorem connected_height_coefficient_room (q : ℤ) (hq : 3 ≤ q) :
    2 * q - 1 ≤ q * (q - 1) ∧ (q - 1) ^ 2 + 1 ≤ q * (q - 1) := by
  constructor
  · have hp : 0 ≤ q * (q - 3) := mul_nonneg (by omega) (by omega)
    nlinarith
  · nlinarith

/-- The positive rational margin used in the quantitative Tribonacci entry. -/
theorem tribonacci_persistence_margin :
    (223 / 46500 : ℚ) - 1807 / 1000000 = 277949 / 93000000 ∧
    (0 : ℚ) < 223 / 46500 - 1807 / 1000000 := by
  norm_num

end ArithmeticTopology.EndpointAlgebra

#print axioms ArithmeticTopology.EndpointAlgebra.integer_witness_numerator
#print axioms ArithmeticTopology.EndpointAlgebra.integer_witness_expansion
#print axioms ArithmeticTopology.EndpointAlgebra.square_has_double_root
#print axioms ArithmeticTopology.EndpointAlgebra.integer_witness_double_root
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_witness_numerator
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_witness_expansion
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_reciprocal
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_root_reciprocal
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_witness_double_root
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_prefix_digit_action
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_block_digit_action
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_fixed_identity
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_seed_defect
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_centered_remainder
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_endpoint_remainder
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_root_factorization
#print axioms ArithmeticTopology.EndpointAlgebra.squared_quotient_double_zero
#print axioms ArithmeticTopology.EndpointAlgebra.integer_rational_double_zero
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_rational_double_zero
#print axioms ArithmeticTopology.EndpointAlgebra.square_height_digit_threshold
#print axioms ArithmeticTopology.EndpointAlgebra.connected_height_coefficient_room
#print axioms ArithmeticTopology.EndpointAlgebra.tribonacci_persistence_margin
