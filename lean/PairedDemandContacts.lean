import Std

namespace PairedDemandContacts

variable {S : Type} (shift : S → S) (P N : S → Prop) (R : S → S → Prop)
  (inj : ∀ x y, shift x = shift y → x = y)
  (disj : ∀ x, P x → N x → False)
  (contact : ∀ x y, R x y → P x ∧ N y ∧ shift x = y)
  {u v : S} (uv : shift u = v) (vu : shift v = u)

include contact uv vu inj in
theorem touch (x y : S) (h : R x y) :
    (x = u ∨ x = v) ↔ (y = u ∨ y = v) := by
  have eq := (contact x y h).2.2
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr (eq.symm.trans uv)
    · exact Or.inl (eq.symm.trans vu)
  · rintro (rfl | rfl)
    · exact Or.inr (inj x v (eq.trans vu.symm))
    · exact Or.inl (inj x u (eq.trans uv.symm))

/- A selected contact touching a hole pair forces it to be mixed. -/
include contact uv vu inj disj in
theorem requiresMixed (x y : S) (h : R x y)
    (t : (x = u ∨ x = v) ∨ (y = u ∨ y = v)) :
    (P u ∧ N v) ∨ (P v ∧ N u) := by
  have ht := touch shift P N R inj contact uv vu x y h
  have hx : x = u ∨ x = v := t.elim id ht.mpr
  have hy := ht.mp hx
  obtain ⟨p, n, _⟩ := contact x y h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (disj _ p n).elim
  · exact Or.inl ⟨p, n⟩
  · exact Or.inr ⟨p, n⟩
  · exact (disj _ p n).elim

/- On an oriented mixed pair, either both columns remain or exactly the
    internal contact has been taken. No exterior contact can take one. -/
include contact uv inj in
theorem together :
    ((∃ y, R u y) ↔ R u v) ∧ ((∃ x, R x v) ↔ R u v) := by
  constructor
  · constructor
    · rintro ⟨y, h⟩
      have e := (contact u y h).2.2.symm.trans uv
      exact e ▸ h
    · exact fun h => ⟨v, h⟩
  · constructor
    · rintro ⟨x, h⟩
      have e := inj x u ((contact x v h).2.2.trans uv.symm)
      exact e ▸ h
    · exact fun h => ⟨u, h⟩

#print axioms touch
#print axioms requiresMixed
#print axioms together
end PairedDemandContacts
