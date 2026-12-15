import Std

/- Signed boundary sums on a three-edge cut. The incidence double
count and the bipartition are the hypotheses, not formalized here. -/
namespace ThreePortColourBalance

theorem states (m₀ m₁ m₂ n₀ n₁ n₂ : Nat) (a b c e f : Int)
    (h₀ : (m₀ : Int) = a + 3 * b) (h₁ : (m₁ : Int) = a + 3 * c)
    (h₂ : (m₂ : Int) = a + 3 * f)
    (l₀ : (n₀ : Int) = e + b) (l₁ : (n₁ : Int) = e + c)
    (l₂ : (n₂ : Int) = e + f)
    (h : m₀ + m₁ + m₂ = 3)
    (v₀ : n₀ ≤ m₀) (v₁ : n₁ ≤ m₁) (v₂ : n₂ ≤ m₂) :
    (m₀ = 1 ∧ m₁ = 1 ∧ m₂ = 1 ∧ n₀ = n₁ ∧ n₁ = n₂) ∨
    ((m₀ = 3 ∨ m₁ = 3 ∨ m₂ = 3) ∧ n₀ + n₁ + n₂ = 1) := by
  omega

#print axioms states

end ThreePortColourBalance
