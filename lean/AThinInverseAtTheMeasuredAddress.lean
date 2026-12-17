import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
Trace and order identities in a saturation inference FZ = I.
The formal coefficient ring is commutative. No matrix commutation is assumed,
except that an approximating polynomial commutes with its argument.
-/

namespace AThinInverseAtTheMeasuredAddress

section Products

variable {R : Type} [Ring R]

theorem transposeError (M L Mt : R) :
    M - Mt = M * (1 - L) - (1 - L) * Mt + (M * L - L * Mt) := by
  noncomm_ring

theorem transposeLink (M N Mt Nt L : R)
    (n : N = L + L - Mt) (nt : Nt = L + L - M) :
    M * N - Nt * Mt = (M * L - L * Mt) + (M * L - L * Mt) := by
  rw [n, nt]
  noncomm_ring

theorem twist (M N Mt L : R) (n : N = L + L - Mt) :
    M * N - N * M =
      ((1 - L) * M - M * (1 - L)) + ((1 - L) * M - M * (1 - L)) +
      (M * (M - Mt) - (M - Mt) * M) := by
  rw [n]
  noncomm_ring

theorem slide (M N T : R) :
    T * M - M * T =
      T * M * (1 - M * N * T) - (1 - T * (M * N)) * M * T +
      T * M * (M * N - N * M) * T := by
  noncomm_ring

theorem finish (M N T : R) :
    1 - N * T * M =
      1 - M * N * T + (M * N - N * M) * T - N * (T * M - M * T) := by
  noncomm_ring

theorem returnError (X : R) :
    1 - X * X = (1 - X) + (1 - X) - (1 - X) * (1 - X) := by
  noncomm_ring

end Products

section Rectangles

open Matrix

variable {r w R : Type} [Fintype r] [Fintype w] [DecidableEq r] [DecidableEq w] [CommRing R]

omit [DecidableEq r] [DecidableEq w] in
theorem transported (Z : Matrix r w R) (F A : Matrix w r R) (B : Matrix r w R)
    (f : Matrix w w R) (comm : A * B * f = f * (A * B)) :
    (Z * f * A) * (B * A) * (B * f * F) =
      Z * ((A * B * f) * (A * B * f)) * F := by
  calc
    _ = Z * ((f * (A * B)) * (A * B * f)) * F := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← comm]

theorem compare (A : Matrix w r R) (B : Matrix r w R) (f : Matrix w w R) :
    trace ((1 - B * f * A) * (1 - B * f * A)) =
      trace (1 : Matrix r r R) - trace (1 : Matrix w w R) +
      trace ((1 - A * B * f) * (1 - A * B * f)) := by
  have h : trace (B * f * A * (B * f * A)) = trace (A * B * f * (A * B * f)) := by
    calc
      _ = trace (B * f * A * (B * f) * A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm _ A]; simp only [Matrix.mul_assoc]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul (1 : Matrix w w R),
    one_mul, mul_sub, mul_one]
  simp only [trace_sub, h, trace_mul_cycle B f A]
  ring

omit [DecidableEq r] in
theorem fromRows (Z : Matrix r w R) (F A : Matrix w r R) (B : Matrix r w R)
    (f : Matrix w w R) :
    (B * f * F) * (Z * f * A) - B * (f * f) * A =
      B * f * (F * Z - 1) * f * A := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq r] [DecidableEq w] in
theorem bothSides (A : Matrix w r R) (B : Matrix r w R) (f : Matrix w w R)
    (comm : A * B * f = f * (A * B)) :
    (B * A) * (B * (f * f) * A) = (B * f * A) * (B * f * A) ∧
      (B * (f * f) * A) * (B * A) = (B * f * A) * (B * f * A) := by
  constructor
  · calc
      _ = B * (A * B * f) * f * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [comm]; simp only [Matrix.mul_assoc]
  · calc
      _ = B * f * (f * (A * B)) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← comm]; simp only [Matrix.mul_assoc]

end Rectangles


/-- Error accounting after all the displayed products are evaluated on
one vector. C bounds either-sided multiplication, δ bounds the two
starting errors in the unnormalized matrix norm. -/
theorem account {C δ s k d p : ℝ}
    (hc : 1 ≤ C) (hd : 0 ≤ δ)
    (symm : s ≤ 2 * C * δ)
    (twistCost : k ≤ 4 * C * δ + 2 * C * s)
    (slideCost : d ≤ 4 * C^3 * δ + C^3 * k)
    (last : p ≤ 2 * C * δ + k * C + C * d + 3 * C^2 * δ) :
    p ≤ 25 * C^6 * δ := by
  have h1 : 0 ≤ C := by linarith
  have h2 : k ≤ 8 * C^2 * δ := by
    have a := mul_le_mul_of_nonneg_left symm (show 0 ≤ 2 * C by positivity)
    have b := mul_le_mul_of_nonneg_left hc (show 0 ≤ C * δ by positivity)
    nlinarith
  have h3 : d ≤ 12 * C^5 * δ := by
    have a := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C^3 by positivity)
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 3 ≤ (5 : ℕ) by decide)) hd
    nlinarith
  have b1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 1 ≤ (6 : ℕ) by decide)) hd
  have b2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ (6 : ℕ) by decide)) hd
  have b3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 3 ≤ (6 : ℕ) by decide)) hd
  have c1 := mul_le_mul_of_nonneg_right h2 h1
  have c2 := mul_le_mul_of_nonneg_left h3 h1
  nlinarith

#print axioms compare
#print axioms fromRows
#print axioms bothSides
#print axioms transported
#print axioms transposeError
#print axioms transposeLink
#print axioms twist
#print axioms slide
#print axioms finish
#print axioms returnError
#print axioms account
end AThinInverseAtTheMeasuredAddress
