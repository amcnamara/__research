import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

/-! One activated transition, the four-row unsigned period, and independent
signed lifts measured by successive positive/negative probes. -/
namespace JumpInAHiddenPath

abbrev F := ZMod 2
def jump (q : ℕ → Prop) (j : ℕ) := q (4*j) ∧ ¬ q (4*j-1)

theorem separates {q : ℕ → Prop} (mq : Monotone q) {i j : ℕ}
    (p : jump q i) (r : jump q j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (r.2 (mq (show 4*i ≤ 4*j-1 by omega) p.1))
  · exact h
  · exact False.elim (p.2 (mq (show 4*j ≤ 4*i-1 by omega) r.1))

theorem step {q : ℕ → Prop} (mq : Monotone q) {i : ℕ}
    (p : jump q i) (j : ℕ) : q j ↔ 4*i ≤ j := by
  refine ⟨fun h => ?_, fun h => mq h p.1⟩
  by_contra e
  exact p.2 (mq (show j ≤ 4*i-1 by omega) h)

theorem period (w x y z t a b : F)
    (h : w+x+a = 0) (i : x+y+b = 0) (j : y+z+a = 0) (l : z+t+b = 0) :
    w = t := by
  have two : (2 : F) = 0 := by decide
  linear_combination h - i - j + l + y*two - t*two

def pos (j r : ℕ) : F := if r = 4*j then 1 else 0
def neg (j r : ℕ) : F := pos j (r+1)

theorem kills (j r : ℕ) : neg j r + pos j (r+1) = 0 := by
  simp only [neg, pos]
  split <;> decide

theorem extract (S : Finset ℕ) (a : ℕ → F) (j : ℕ) (hj : j ∈ S) :
    (∑ i ∈ S, a i * pos j (4*i)) = a j := by
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp [pos]
  · intro k _ h
    simp [pos, show 4*k ≠ 4*j by omega]

#print axioms separates
#print axioms step
#print axioms period
#print axioms kills
#print axioms extract

end JumpInAHiddenPath
