import PairedReachedSyndromes

/-! Move one raw test to another on addresses with unknown numbers of witnesses. -/
namespace PairedPrismRowSymmetry
open ShortParity PairedReachedSyndromes
variable {n m : Nat}
variable (M : Mask n → Mask m) (linear : ∀ x y, M (sx x y) = sx (M x) (M y))
  (P : Mask n → Mask n) (addP : ∀ x y, P (sx x y) = sx (P x) (P y))
  (fixed : ∀ x, M x = emptyMask → P x = x)
  (pre : Mask m → Mask n) (right : ∀ x, M (pre (M x)) = M x)

def induced (M : Mask n → Mask m) (P : Mask n → Mask n)
    (pre : Mask m → Mask n) (s : Mask m) := M (P (pre s))

include linear addP fixed right

/-- The value is independent of which preimage was used. -/
theorem wellDefined (x : Mask n) :
    induced M P pre (M x) = M (P x) := by
  have d : M (sx (pre (M x)) x) = emptyMask := by rw [linear,right,sx_self]
  have h := congrArg M (fixed _ d)
  rw [addP,linear,d] at h
  exact eq_of_sx_empty h

/-- The involution descends to a bijection on the paired addresses and swaps tests. -/
theorem fixedRead (inv : ∀ x, P (P x) = x) (wt : ∀ x, weight (P x) = weight x)
    (i j : Fin m) (test : ∀ x, M (P x) i = M x j)
    (v : Mask n) (unchanged : P v = v)
    (t : Nat) (s : Mask m) (h : reached M t s ∧ reached M t (sx s (M v))) :
    let f := induced M P pre
    (reached M t (f s) ∧ reached M t (sx (f s) (M v))) ∧
      f (f s) = s ∧ f s i = s j := by
  obtain ⟨⟨x,hx,rfl⟩,y,hy,eq⟩ := h
  have map := wellDefined M linear P addP fixed pre right
  have h' := map y
  rw [eq, ← linear, map, addP, unchanged, linear] at h'
  dsimp only
  rw [map,map,inv]
  exact ⟨⟨⟨P x, by rw [wt]; exact hx, rfl⟩,
          ⟨P y, by rw [wt]; exact hy, h'.symm⟩⟩, rfl, test x⟩

#print axioms wellDefined
#print axioms fixedRead
end PairedPrismRowSymmetry
