import Std.Tactic

namespace NoisyColdConditionals

/-- Counts use a common denominator. The two trimmed endpoints bound both true
children even when a child is impossible. The remaining normalizer pays 2e. -/
theorem clippedChild (d a p e : Nat) (hp : p ≤ d)
    (hleft : a ≤ p + e) (hright : p ≤ a + e) :
    (d - 2*e) * (a-e) ≤ ((a-e) + (d-a-e)) * p ∧
    (d - 2*e) * (d-a-e) ≤ ((a-e) + (d-a-e)) * (d-p) := by
  have normalizer : d - 2*e ≤ (a-e) + (d-a-e) := by omega
  exact ⟨Nat.mul_le_mul normalizer (by omega), Nat.mul_le_mul normalizer (by omega)⟩

def productAlong (value : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | t :: rest => value t * productAlong value rest

/-- The product bound applies to one adaptive path, whose conditional factors
can come from different histories at each step. Denominators are cleared locally. -/
theorem pathProduct (pairs : List (Nat × Nat))
    (localBound : ∀ t ∈ pairs, t.1 ≤ t.2) :
    productAlong Prod.fst pairs ≤ productAlong Prod.snd pairs := by
  induction pairs with
  | nil => simp [productAlong]
  | cons t rest ih =>
    have head := localBound t (by simp)
    have tail := ih (by intro u hu; exact localBound u (by simp [hu]))
    exact Nat.mul_le_mul head tail

#print axioms clippedChild
#print axioms pathProduct

end NoisyColdConditionals
