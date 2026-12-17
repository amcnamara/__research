import Mathlib

namespace OneUndeterminedShareBetweenTwoReadings

def inside (l r j : ℕ) := l ≤ j ∧ j < r

/-- An interval of the three passes that is neither empty nor the entire
list must distinguish a mask share from the third share. -/
theorem partialShare (k l r : ℕ) (live : l < r) (endBound : r ≤ 3*k)
    (proper : 0 < l ∨ r < 3*k) :
    ∃ j < k, ¬ ((inside l r j ↔ inside l r (j+2*k)) ∧
      (inside l r (j+k) ↔ inside l r (j+2*k))) := by
  unfold inside
  by_cases lo : l < k
  · by_cases shorter : r ≤ l+2*k
    · exact ⟨l, by omega⟩
    by_cases first : l = 0
    · exact ⟨r-2*k, by omega⟩
    exact ⟨0, by omega⟩
  by_cases mid : l < 2*k
  · exact ⟨l-k, by omega⟩
  exact ⟨l-2*k, by omega⟩

section
variable {I K : Type} [DecidableEq I] [AddCommGroup K]
variable (pivot : (I → K) → I) (bias : (I → K) → K)

/-- Swap an independent challenge with the measured value. This uses
subtraction so it applies before specializing to characteristic two. -/
def rekey (a : (I → K) × K) : (I → K) × K :=
  (Function.update a.1 (pivot a.1) (a.2 - bias a.1), a.1 (pivot a.1) + bias a.1)

theorem involution
    (stable : ∀ R q, pivot (Function.update R (pivot R) q) = pivot R)
    (fixed : ∀ R q, bias (Function.update R (pivot R) q) = bias R) :
    Function.Involutive (rekey pivot bias) := by
  rintro ⟨R,q⟩
  simp [rekey, stable, fixed]
end

def sign (a : Bool) : ℤ := if a then -1 else 1

theorem corner (x y a b : Bool) :
    (if x = a ∧ y = b then (4:ℤ) else 0) - 1 =
      sign (x ^^ a) + sign (y ^^ b) + sign ((x ^^ y) ^^ (a ^^ b)) := by
  revert x y a b
  decide

#print axioms partialShare
#print axioms involution
#print axioms corner
end OneUndeterminedShareBetweenTwoReadings
