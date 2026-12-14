import Mathlib.Analysis.Complex.Basic

namespace LocalSignsInANamedComparison

def signs {X : Type} (f : X → ℝ) := ∀ x, f x = 1 ∨ f x = -1

def row {X Y V : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (A : X → V) (B : Y → V) (f : X → ℝ) (g : Y → ℝ) : V :=
  (∑ i, f i • A i) + ∑ j, g j • B j

/-- For a named comparison with no errors, replace one listed sign so that
    the outcome is forbidden. Its amplitude on the original sign pair is
    exactly the difference in that single coordinate. -/
theorem forced_row {X Y V : Type} [Fintype X] [Fintype Y] [AddCommGroup V] [Module ℝ V]
    (A : X → V) (B : Y → V) (x : X) (y : Y)
    (η : ℝ) (bit : η = 1 ∨ η = -1)
    (zero : ∀ f g, signs f → signs g → f x + η * g y = 0 → row A B f g = 0)
    (f : X → ℝ) (g : Y → ℝ) (hf : signs f) (hg : signs g) :
    row A B f g = (f x + η * g y) • A x := by
  classical
  let p (i : X) := if i = x then -(η * g y) else f i
  have hp : signs p := by
    intro i
    by_cases hi : i = x
    · rcases bit with h|h <;> rcases hg y with k|k <;> simp [p, hi, h, k]
    · simpa [p, hi] using hf i
  have vanish : row A B p g = 0 := zero p g hp hg (by simp [p])
  calc
    row A B f g = row A B f g - row A B p g := by simp [vanish]
    _ = ∑ i, (f i - p i) • A i := by simp [row, sub_smul, Finset.sum_sub_distrib]
    _ = (f x + η * g y) • A x := by
      rw [Finset.sum_eq_single x]
      · simp [p]
      · intro i _ hi
        simp [p, hi]
      · simp

#print axioms forced_row

end LocalSignsInANamedComparison
