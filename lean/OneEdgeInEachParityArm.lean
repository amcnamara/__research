import Std

namespace OneEdgeInEachParityArm

variable {I : Type}
abbrev zero : I → Bool := fun _ => false
abbrev add (x y : I → Bool) := fun i => x i ^^ y i

section
variable (W : Bool → (I → Bool) → Prop) (line : I → Bool)
variable (closed : ∀ s x y, W s x → W s y → W s (add x y))
variable (disjoint : ∀ s x, W s x → W (!s) x → x = zero)
variable (recover : ∀ s x, W s x → W (!s) x ∨ W (!s) (add x line))

include closed disjoint recover in
theorem rankOne (s : Bool) {x y : I → Bool} (hx : W s x) (hy : W s y)
    (nx : x ≠ zero) (ny : y ≠ zero) : x = y := by
  have a := (recover s x hx).resolve_left (fun h => nx (disjoint s x hx h))
  have b := (recover s y hy).resolve_left (fun h => ny (disjoint s y hy h))
  have aux : add (add x line) (add y line) = add x y := by
    funext i
    unfold add
    cases x i <;> cases y i <;> cases line i <;> rfl
  have eq := closed (!s) _ _ a b
  rw [aux] at eq
  have h := disjoint s _ (closed s _ _ hx hy) eq
  funext i
  have hi := congrFun h i
  change (x i ^^ y i) = false at hi
  simpa using hi

end

abbrev send (i y a z p l e : Bool) : Prop :=
  ((i ^^ l) → (y ^^ z) = p) ∧ ((!(i ^^ l)) → (a ^^ z) = (p ^^ e))

theorem functional (i y a z p l e : Bool) :
    send i y a z p l e ↔ z = (p ^^ y ^^ ((!(i ^^ l)) && (y ^^ a ^^ e))) := by
  revert i y a z p l e
  decide

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem privateProjection (i j y a p q l m e : Bool) :
    (∃ z, send i y a z p l e ∧ send j y a z q m e) ↔
    ((i ^^ j ^^ l ^^ m) && (y ^^ a ^^ e)) = (p ^^ q) := by
  simp only [functional, exists_eq_left]
  revert i j y a p q l m e
  decide

#print axioms rankOne
#print axioms functional
#print axioms privateProjection

end OneEdgeInEachParityArm
