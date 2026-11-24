import PhysicalPnp.QuantumCausalRouting

/-! Evaluate the computational basis trajectory of the unitary sweep with a
pair of vector updates per edge. This avoids nested function updates when
running the full 1,652-bit example. -/
namespace PhysicalPnp.QuantumCausalRouting

private theorem set_get (x : Vector Bool L) (i : Fin L) (b : Bool) :
    (x.set i.val b).get=Function.update x.get i b := by
  funext j
  change (x.set i.val b)[j.val]=_
  by_cases eq : j=i
  · subst j
    rw [Vector.getElem_set_self,Function.update_self]
  · have diff : i.val≠j.val := fun h=>eq (Fin.ext h.symm)
    rw [Vector.getElem_set_ne _ _ diff,Function.update_of_ne eq]
    rfl

def vectorEdge (a i j : Fin L) (x : Vector Bool L) : Vector Bool L :=
  let p := gate (decide (i=a)) (x.get i,x.get j)
  (x.set i.val p.1).set j.val p.2

theorem edge_eq (a i j : Fin L) (x : Vector Bool L) :
    (vectorEdge a i j x).get=edge a i j x.get := by
  simp only [vectorEdge,set_get,edge]

def vectorMove (a : Fin L) : (r : ℕ) → (r<L) → Vector Bool L → Vector Bool L
  | 0,_,x=>x
  | r+1,h,x=>vectorMove a r (by omega) (vectorEdge a ⟨r,by omega⟩ ⟨r+1,h⟩ x)

theorem move_eq (a : Fin L) (r : ℕ) (h : r<L) (x : Vector Bool L) :
    (vectorMove a r h x).get=move a r h x.get := by
  induction r generalizing x with
  | zero=>rfl
  | succ r ih=>rw [vectorMove,move,ih,edge_eq]

end PhysicalPnp.QuantumCausalRouting
