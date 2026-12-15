import Std

namespace FreeEndpointInALocalAffineTransfer

def gate {I : Type} (i u v : I) (b e : Bool) (x : I → Bool) : Bool :=
  if x i = b then (x u ^^ x v) ^^ e else false

def flip {I : Type} [DecidableEq I] (z : I → Bool) (u : I) : I → Bool :=
  fun j => if j = u then !(z j) else z j

-- In a crossing block the overwritten component either disables the
-- hidden selector or satisfies both target bits, independent of the flip.
theorem crossing {I : Type} [DecidableEq I] (z : I → Bool) (i u v j : I)
    (b e : Bool) (clean : (z i ≠ b ∧ i ≠ j) ∨
      ((z u ^^ z v) = e ∧ u ≠ j ∧ v ≠ j)) :
    gate i u v b e z = false ∧ gate i u v b e (flip z j) = false := by
  rcases clean with ⟨h,d⟩ | ⟨s,p,q⟩
  · constructor
    · exact if_neg h
    · apply if_neg
      unfold flip
      rw [if_neg d]
      exact h
  · have off : ∀ x : Bool, (x ^^ x) = false := by decide
    constructor
    · unfold gate
      rw [s,off,ite_self]
    · unfold gate flip
      rw [if_neg p,if_neg q,s,off,ite_self]

-- Inside that component a single flip cannot both activate the selector
-- and break its required parity.
theorem internalBlock {I : Type} [DecidableEq I] (z : I → Bool) (i u v j : I)
    (b e : Bool) (hi : u ≠ i) (hv : v ≠ i)
    (off : z i ≠ b) (even : (z u ^^ z v) = e) :
    gate i u v b e z = false ∧ gate i u v b e (flip z j) = false := by
  apply crossing
  by_cases d : i = j
  · subst j
    exact Or.inr ⟨even,hi,hv⟩
  · exact Or.inl ⟨off,d⟩

theorem highFromFreeEndpoint {I : Type} [DecidableEq I]
    (z : I → Bool) (i u v : I) (b e : Bool) (hi : i ≠ u) (hv : v ≠ u)
    (g a : (I → Bool) → Bool)
    (transfer : ∀ x, gate i u v b e x = (g x ^^ a x))
    (atLow : g z = false) (atFlip : g (flip z u) = false)
    (free : a z = a (flip z u)) : z i ≠ b := by
  intro active
  have same : gate i u v b e z = gate i u v b e (flip z u) := by
    rw [transfer,transfer,atLow,atFlip,free]
  have bad : ∀ x y t : Bool, ((x ^^ y) ^^ t) ≠ (((!x) ^^ y) ^^ t) := by decide
  apply bad (z u) (z v) e
  unfold gate flip at same
  rw [if_neg hi,if_neg hv,if_pos rfl,if_pos active,if_pos active] at same
  exact same

#print axioms crossing
#print axioms internalBlock
#print axioms highFromFreeEndpoint

end FreeEndpointInALocalAffineTransfer
