import Std.Tactic

namespace CanonicalSATCornerOrder

/-- The sign triple of ordinal i after deleting the lexicographic corner h. -/
def atSlot (h i : Nat) := if i < h then i else i+1

def subsetBits (x y : Nat) : Bool := (x &&& y) == x

def comparable (h k : Nat) : Bool :=
    (List.range 7).all fun i => subsetBits (atSlot h i) (atSlot k i)

theorem corner_order : ∀ h k : Fin 8,
    comparable h.val k.val = true ↔
      h.val = k.val ∨ (h.val = k.val+1 ∧ k.val % 2 = 0) := by decide

theorem early_threshold {m e r err : Nat} (he : m ≤ 4*e) (hf : 4*e ≤ 3*m)
    (hr : r < m) (hs : err ≤ r) :
    4*e ≤ 3*m+err ∧ 3*m+err < 4*m ∧ err < 4*e := by omega

#print axioms corner_order
#print axioms early_threshold
end CanonicalSATCornerOrder
