import Std.Tactic

namespace SignedStarBasisDistance

def syndrome (row : Nat → Nat) (names : List Nat) : Nat :=
  (names.map row).foldr Nat.xor 0

theorem joinSyndrome (row : Nat → Nat) (xs ys : List Nat) :
    syndrome row (xs ++ ys) = syndrome row xs ^^^ syndrome row ys := by
  induction xs with
  | nil => simp [syndrome]
  | cons x xs ih =>
    change row x ^^^ syndrome row (xs ++ ys) = (row x ^^^ syndrome row xs) ^^^ syndrome row ys
    rw [ih, Nat.xor_assoc]

/-- A nonempty product of held-out signs and its basis expression form
a genuine nonzero row dependency on distinct row names. -/
theorem heldOutDistance (row : Nat → Nat) (d : Nat)
    (distance : ∀ names : List Nat, names.Nodup → names ≠ [] →
      syndrome row names = 0 → d ≤ names.length)
    (outside inside : List Nat) (separate : (outside ++ inside).Nodup)
    (nonempty : outside ≠ []) (equal : syndrome row outside = syndrome row inside) :
    d ≤ outside.length + inside.length := by
  have nz : outside ++ inside ≠ [] := by
    cases outside with
    | nil => contradiction
    | cons x xs => simp
  have dep : syndrome row (outside ++ inside) = 0 := by
    rw [joinSyndrome, equal, Nat.xor_self]
  simpa using distance (outside ++ inside) separate nz dep

/-- The certified decoding radius leaves room for positive-order
score moments before a collision can identify two distinct masks. -/
theorem certifiedWindow (radius steps b d : Nat) (hr : 112*radius ≤ 107*b)
    (hs : 400*steps ≤ b) (hd : 23*b < 12*d) :
    2*(radius+steps) < d := by omega

#print axioms heldOutDistance
#print axioms certifiedWindow

end SignedStarBasisDistance
