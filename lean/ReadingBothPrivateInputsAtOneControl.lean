import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ReadingBothPrivateInputsAtOneControl

theorem second_branch {X : Type} [Fintype X] [DecidableEq X]
    (K : X → X → ℝ) (n : ℝ)
    (self : ∀ x y, ∑ u, K x u * K u y = if x = y then n^2 else 0) (g : X → ℝ)
    (x : X) : ∑ u, K x u * (∑ y, K u y * g y) = n^2 * g x := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, self]
  simp

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Walsh transform of the private input, with its scalar factor omitted. -/
def scan (W : B → B → ℝ) (g : B → B → ℝ) (t z : B) : ℝ :=
  ∑ s, W t s * g s z

def move (shift : B → B → B) (g : B → B → ℝ) (t z : B) : ℝ := g t (shift t z)

def decode (W : B → B → ℝ) (shift : B → B → B) (g : B → B → ℝ) :=
  scan W (move shift (scan W g))

theorem decode_left (W : B → B → ℝ) (shift : B → B → B) (zero : B) (n : ℝ)
    (self : ∀ x y, ∑ u, W x u * W u y = if x = y then n else 0)
    (flat : ∀ x, ∑ u, W x u = if x = zero then n else 0)
    (fixed : ∀ z, shift zero z = z) (f : B → ℝ) (t z : B) :
    decode W shift (fun _ => f) t z = n * f z := by
  have invariant : move shift (scan W (fun _ => f)) = scan W (fun _ => f) := by
    funext x y
    by_cases h : x = zero
    · simp [move, h, fixed]
    · simp [move, scan, ← Finset.sum_mul, flat, h]
  unfold decode
  rw [invariant]
  unfold scan
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, self]
  simp

theorem decode_right (W : B → B → ℝ) (shift : B → B → B) (n : ℝ)
    (self : ∀ x y, ∑ u, W x u * W u y = if x = y then n else 0)
    (swap : ∀ x z, shift x (shift x z) = z)
    (g : B → B → ℝ) (t z : B) :
    decode W shift (decode W shift g) t z = n^2 * g t z := by
  have twice (h : B → B → ℝ) (x z : B) : scan W (scan W h) x z = n * h x z := by
    unfold scan
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, self]
    simp
  have undo : move shift (scan W (decode W shift g)) = fun x z => n * scan W g x z := by
    funext x y
    simp only [decode, move, twice, swap]
  rw [decode, undo, pow_two, mul_assoc, ← twice g t z]
  unfold scan
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

#print axioms second_branch
#print axioms decode_left
#print axioms decode_right
end ReadingBothPrivateInputsAtOneControl
