import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ParityEstimatorProducts
open Matrix
variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def square (σ B : M) : ℝ := (σ * B * B).trace.re

/-- D is the unnormalized anticommutator, twice the Fourier coefficient. -/
def pairError (σ D B C : M) : ℝ :=
  square σ B + square σ C - (D * B * C).trace.re

def cubic (σ A B C : M) : ℝ := (σ * A * B * C).trace.re

lemma split {σ A B C D : M} (h : D = σ * A + A * σ) :
    (D * B * C).trace.re = cubic σ A B C + cubic σ B C A := by
  rw [h, add_mul, add_mul, trace_add, Complex.add_re]
  unfold cubic
  rw [mul_assoc A σ B, mul_assoc A (σ * B) C, trace_mul_comm A]

/-- Multiplication errors under a common density. No cyclic commutation of
the three estimates is assumed. -/
theorem triple {σ A B C D E F : M}
    (hA : D = σ * A + A * σ)
    (hB : E = σ * B + B * σ)
    (hC : F = σ * C + C * σ) :
    pairError σ D B C + pairError σ E C A + pairError σ F A B =
      2 * (square σ A + square σ B + square σ C -
        (cubic σ A B C + cubic σ B C A + cubic σ C A B)) := by
  unfold pairError
  rw [split hA, split hB, split hC]
  ring

/-- Supply the three contraction bounds for ordered products under σ. -/
theorem ordered {σ A B C D E F : M} {p q r k : ℝ}
    (hA : D = σ * A + A * σ)
    (hB : E = σ * B + B * σ)
    (hC : F = σ * C + C * σ)
    (hp : p ≤ square σ A + square σ C - 2 * cubic σ A B C)
    (hq : q ≤ square σ B + square σ A - 2 * cubic σ B C A)
    (hr : r ≤ square σ C + square σ B - 2 * cubic σ C A B)
    (a : pairError σ D B C ≤ k) (b : pairError σ E C A ≤ k)
    (c : pairError σ F A B ≤ k) :
    p + q + r ≤ 3 * k := by
  linarith only [triple hA hB hC, hp, hq, hr, a, b, c]

/-- The cost of conditioning on one parity before estimating a second one.
Supply information terms for any basis containing both. -/
theorem supplied {x y u v s d : ℝ}
    (hq : 2 * (u + v) ≤ 4 * (x + y) / 5 + 4 * s)
    (hr : 4 * y / 5 ≤ 2 * v + s)
    (h : d ≤ x - 5 * (x - 2 * u - s)) :
    d ≤ 30 * s := by
  linarith

#print axioms triple
#print axioms ordered
#print axioms supplied
end ParityEstimatorProducts
