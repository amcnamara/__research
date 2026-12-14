import Std

namespace OneTestedAncestor

/- The columns of a rigid matching row are named by the edge and side.
   Chosen virtual edges include both sides. -/
variable {E C : Type} (color : E → C) (marked : C → Prop) (chosen : C → E)
  (forced : E → Bool → Prop) (available : E → Prop)

def present (e : E) (side : Bool) :=
  forced e side ∨ marked (color e) ∧ e = chosen (color e)

theorem noExtraProduct
    (two : ∀ e, forced e false → forced e true → marked (color e))
    (links : ∀ e, marked (color e) → forced e false → forced e true → available e)
    (unique : ∀ e, marked (color e) → available e → e = chosen (color e))
    (e : E) :
    (present color marked chosen forced e false ∧ present color marked chosen forced e true)
      ↔ marked (color e) ∧ e = chosen (color e) := by
  constructor
  · rintro ⟨l,r⟩
    rcases l with fl|done
    · rcases r with fr|done
      · have m := two e fl fr
        exact ⟨m, unique e m (links e m fl fr)⟩
      · exact done
    · exact done
  · exact fun h => ⟨.inr h,.inr h⟩

theorem saturated
    (maximal : ∀ e, available e → forced e false ∧ forced e true)
    (separated : ∀ e f, forced e false → forced f false → color e = color f → e = f)
    (e f : E) (a : available e) (b : available f) (h : color e = color f) : e = f :=
  separated e f (maximal e a).1 (maximal f b).1 h

/- Disjoint ancestor intervals admit monotone lookup of the high endpoint. -/
theorem orderedParents {V : Type} (high : V → V) (rank : V → Nat)
    (rootFirst : ∀ p, rank (high p) ≤ rank p)
    (separate : ∀ p q, rank (high p) < rank (high q) → rank p < rank (high q))
    (p q : V) (le : rank p ≤ rank q) : rank (high p) ≤ rank (high q) := by
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_lt_of_le (Nat.le_trans (rootFirst p) le) (separate q p h)

/- Forbid both pairs exactly by forbidding the two later threshold bits. -/
theorem twoProducts (a b x y u v : Nat) :
    ((x ≤ a ∧ y ≤ b) ∧ (u ≤ a ∧ v ≤ b)) ↔
    (max x u ≤ a ∧ max y v ≤ b) := by
  constructor
  · rintro ⟨⟨x',y'⟩,⟨u',v'⟩⟩
    exact ⟨Nat.max_le.mpr ⟨x',u'⟩,Nat.max_le.mpr ⟨y',v'⟩⟩
  · rintro ⟨l,r⟩
    have hx := Nat.max_le.mp l
    have hy := Nat.max_le.mp r
    exact ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩

#print axioms noExtraProduct
#print axioms saturated
#print axioms orderedParents
#print axioms twoProducts

end OneTestedAncestor
