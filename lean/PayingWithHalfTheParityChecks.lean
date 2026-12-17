import Mathlib.Tactic

namespace PayingWithHalfTheParityChecks
noncomputable section

def part (n : ℕ) : ℝ := ((n % 2 : ℕ) : ℝ) / (n : ℝ)
def slack (n : ℕ) : ℝ := (n : ℝ) - ((n % 2 : ℕ) : ℝ)

theorem pay (n : ℕ) : n * part n = ((n % 2 : ℕ) : ℝ) := by
  by_cases h : n = 0
  · simp [h, part]
  unfold part
  field_simp

theorem halves (a b : ℕ) (odd : (a+b)%2 = 1) (P : ℝ) :
    P - 1 = a * ((P - 1) * part a) + b * ((P - 1) * part b) ∧
    P - 1 = -(a : ℝ) - b + (P + slack a + slack b) ∧
    0 ≤ slack a ∧ 0 ≤ slack b := by
  have n : a%2 + b%2 = 1 := by omega
  have r : ((a%2 : ℕ) : ℝ) + ((b%2 : ℕ) : ℝ) = 1 := by exact_mod_cast n
  have s (x : ℕ) : 0 ≤ slack x := sub_nonneg.mpr (by exact_mod_cast Nat.mod_le x 2)
  refine ⟨?_, ?_, s a, s b⟩
  · calc
      _ = (P - 1) * ((a : ℝ) * part a + (b : ℝ) * part b) := by
        rw [pay, pay, r, mul_one]
      _ = _ := by ring
  unfold slack
  linarith

theorem erase (f g v : ℝ) (h : v = 0 ∨ v = 1) :
    f * g = f * (g * (1-v)) + v * (f * g) ∧
    (v = 0 → g * (1-v) = g) ∧ (v = 1 → g * (1-v) = 0) := by
  rcases h with h|h <;> simp [h]

#print axioms pay
#print axioms halves
#print axioms erase
end
end PayingWithHalfTheParityChecks
