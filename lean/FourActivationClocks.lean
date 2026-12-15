import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- The columns of each table are the two laws for the second set pair.
   Vertices cut the transcript at an arbitrary public bit budget.
   The two events leave out all tardy answers, including any timeouts. -/
namespace FourActivationClocks

structure Rates where
  dead : ℝ
  onlyZero : ℝ
  onlyOne : ℝ
  both : ℝ

/-- One changed half can affect the specified event by at most e. -/
def Neighbors (u : Rates) (e : ℝ) : Prop :=
  |u.dead - u.onlyZero| ≤ e ∧ |u.dead - u.onlyOne| ≤ e ∧
  |u.both - u.onlyZero| ≤ e ∧ |u.both - u.onlyOne| ≤ e

theorem early (a b : Rates) (p e : ℝ)
    (ha : Neighbors a e) (hb : Neighbors b e)
    (falseZero : a.onlyOne ≤ 1 - p)
    (falseOne : b.onlyZero ≤ 1 - p) :
    a.dead + b.dead ≤ 2 * (1-p+e) ∧
    a.onlyZero + b.onlyZero ≤ 2 * (1-p+e) ∧
    a.onlyOne + b.onlyOne ≤ 2 * (1-p+e) ∧
    a.both + b.both ≤ 2 * (1-p+e) := by
  rcases ha with ⟨h₁,h₂,_,h₃⟩
  rcases hb with ⟨h₄,h₅,h₆,_⟩
  rcases abs_le.mp h₁ with ⟨z,_⟩
  rcases abs_le.mp h₂ with ⟨_,u⟩
  rcases abs_le.mp h₃ with ⟨_,v⟩
  rcases abs_le.mp h₄ with ⟨_,w⟩
  rcases abs_le.mp h₅ with ⟨y,_⟩
  rcases abs_le.mp h₆ with ⟨_,x⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- A no-read fair guess, then an exact scan on the remaining mass. -/
theorem attain (p : ℝ) (lo : 1 / 2 ≤ p) (hi : p ≤ 1) :
    0 ≤ 2 * (1 - p) ∧ 0 ≤ 2 * p - 1 ∧
    2 * (1 - p) + (2 * p - 1) = 1 ∧
    (1 - p) + (2 * p - 1) = p := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The captured threshold of eleven twelfths on any one of the laws
    requires a change of at least one eighth on some edge. -/
theorem threshold (p e mass : ℝ) (good : 2/3 ≤ p)
    (fast : 11/12 ≤ mass) (cut : mass ≤ 2 * (1-p+e)) :
    1/8 ≤ e := by linarith

#print axioms early
#print axioms attain
#print axioms threshold
end FourActivationClocks
