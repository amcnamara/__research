import Std

namespace SixTriggersWithOnePassive

abbrev contact (u v y a z e t : Bool) : Prop :=
  (u → (y ^^ z) = t) ∧ (v → (y ^^ z) = t) ∧
  ((!u) → (a ^^ z) = (e ^^ t)) ∧ ((!v) → (a ^^ z) = (e ^^ t)) ∧
  (y → u = v) ∧ ((a ^^ e) → u = v)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem signal (u v y a z e t : Bool) :
    contact u v y a z e t ↔
    (z = (y ^^ t ^^ (!u && (y ^^ a ^^ e)))) ∧ ((y || (a ^^ e)) → u = v) := by
  revert u v y a z e t
  decide

theorem same (p q y a e : Bool) :
    (∃ z : Bool, contact p p y a z e false ∧ contact q q y a z e false) ↔
    ((y ^^ a ^^ e) → p = q) := by
  simp only [signal]
  revert p q y a e
  decide

theorem opposite (p q y a : Bool) :
    (∃ z : Bool, contact p p y a z false false ∧ contact q q y a z false true) ↔
    (y ≠ a ∧ p ≠ q) := by
  simp only [signal]
  revert p q y a
  decide

theorem threeGuards (f g h : Bool) :
    (∃ p q r s : Bool, (f → p = q) ∧ (g → q = r) ∧ (h → r = s) ∧ p ≠ s) ↔
    ¬ (f ∧ g ∧ h) := by
  revert f g h
  decide

#print axioms signal
#print axioms same
#print axioms opposite
#print axioms threeGuards

end SixTriggersWithOnePassive
