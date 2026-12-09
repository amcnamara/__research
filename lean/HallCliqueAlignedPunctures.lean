import Std.Tactic

namespace HallCliqueAlignedPunctures

def change {Word : Type} [DecidableEq Word] (a b : Word) : Nat :=
  if a = b then 0 else 1

theorem equal_at_ceiling {Word : Type} [DecidableEq Word] {a b : Word} {k l u : Nat}
    (hard : k ≤ l) (step : l + change a b ≤ u) (ceiling : u ≤ k) : a = b := by
  by_cases equal : a = b
  · exact equal
  · simp [change, equal] at step
    omega

/-- Two one-edge punctures each have upper bound k, and their intersection has lower
bound k. Their named reports must coincide. -/
theorem agree {Word : Type} [DecidableEq Word] {a b w : Word} {k l u v : Nat}
    (hard : k ≤ l) (left : l + change w a ≤ u) (right : l + change w b ≤ v)
    (ceilingA : u ≤ k) (ceilingB : v ≤ k) : a = b :=
  (equal_at_ceiling hard left ceilingA).symm.trans (equal_at_ceiling hard right ceilingB)

/-- Row and column types index the vertices of the first reported rectangle.
Every new five-set must meet it, since five plus five exceeds eight.
At each marked position the common puncture report avoids both endpoints. -/
theorem rectangle_contradiction {Row Col Word : Type} (r₀ : Row) (c₀ : Col)
    (u : Row → Col → Word) (usesRow : Word → Row → Prop) (usesCol : Word → Col → Prop)
    (rowAgreement : ∀ r c d, u r c = u r d)
    (colAgreement : ∀ c r s, u r c = u s c)
    (avoids : ∀ r c, ¬ usesRow (u r c) r ∧ ¬ usesCol (u r c) c)
    (hits : ∀ w, (∃ r, usesRow w r) ∨ (∃ c, usesCol w c)) : False := by
  rcases hits (u r₀ c₀) with ⟨r, h⟩ | ⟨c, h⟩
  · rw [colAgreement c₀ r₀ r] at h
    exact (avoids r c₀).1 h
  · rw [rowAgreement r₀ c₀ c] at h
    exact (avoids r₀ c).2 h

#print axioms agree
#print axioms rectangle_contradiction
end HallCliqueAlignedPunctures
