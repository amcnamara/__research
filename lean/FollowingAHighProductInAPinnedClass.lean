import Std

namespace HighPair

variable {α : Type}
abbrev Gate (α : Type) := α → Bool → α → α → Bool → Prop

/-- Inputs are ordered only to state a step. A flip changes the order. -/
inductive Path (G : Gate α) (i u : α) : α → α → Prop where
  | here : Path G i u i u
  | flip {x y} : Path G i u x y → Path G i u y x
  | hop {x y z b e} :
    Path G i u x y → G x b y z e → Path G i u x z

def high (D : α → Prop) (lo : α → Bool) (endPin : α → Bool → Prop)
    (j : α) : Prop := ¬D j ∧ endPin j (!lo j)

def gain (D start : α → Prop) (endPin : α → Bool → Prop) : Prop :=
  ∃ j, D j ∧ ¬start j ∧ ∃ b, endPin j b

theorem transport {G : Gate α} {i u x y : α}
    {D start : α → Prop} {lo : α → Bool} {endPin : α → Bool → Prop}
    (fires : ∀ i b u v e, G i b u v e → ¬D i → b = !lo i)
    (matchLow : ∀ i b u v e, G i b u v e → ¬D u → ¬D v → e = (lo u ^^ lo v))
    (fresh : ∀ i b u v e, G i b u v e → D v → ¬start v)
    (propagate : ∀ i b u v e, G i b u v e → endPin i b →
        ∀ a, endPin u a → endPin v (a ^^ e))
    (hi : high D lo endPin i) (hu : high D lo endPin u)
    (path : Path G i u x y) :
    (high D lo endPin x ∧ high D lo endPin y) ∨ gain D start endPin := by
  induction path with
  | here => exact .inl ⟨hi, hu⟩
  | flip _ ih =>
    rcases ih with h | h
    · exact .inl ⟨h.2, h.1⟩
    · exact .inr h
  | @hop x y z b e _ g ih =>
    rcases ih with ⟨hx, hy⟩ | h
    · have f : endPin x b := by
        rw [fires x b y z e g hx.1]
        exact hx.2
      have hz := propagate x b y z e g f _ hy.2
      by_cases dz : D z
      · exact .inr ⟨z, dz, fresh x b y z e g dz, _, hz⟩
      · have flipXor : ∀ a c : Bool, ((!a) ^^ (a ^^ c)) = !c := by decide
        rw [matchLow x b y z e g hy.1 dz, flipXor] at hz
        exact .inl ⟨hx, dz, hz⟩
    · exact .inr h

/-- A successful path ending at a low pin must have fixed a new deletion. -/
theorem impossibleEnd {D start : α → Prop} {lo : α → Bool}
    {endPin : α → Bool → Prop} {x y : α}
    (consistent : ∀ b c, endPin y b → endPin y c → b = c)
    (low : endPin y (lo y))
    (outcome : (high D lo endPin x ∧ high D lo endPin y) ∨ gain D start endPin) :
    gain D start endPin := by
  rcases outcome with ⟨_, hy⟩ | h
  · have h := consistent _ _ hy.2 low
    cases e : lo y <;> rw [e] at h <;> contradiction
  · exact h

/-- The two labelled halves of a switch are disjoint and exhaust its input. -/
theorem switch :
    ∀ w p sign : Bool,
      let l := w && (p ^^ sign)
      let r := w && (p ^^ !sign)
      (l && r) = false ∧ (l ^^ r) = w ∧
      (w && (l ^^ p ^^ sign)) = false ∧
      (w && (r ^^ p ^^ !sign)) = false := by decide

#print axioms transport
#print axioms impossibleEnd
#print axioms switch

end HighPair
