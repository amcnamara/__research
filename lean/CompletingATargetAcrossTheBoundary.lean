import Mathlib.LinearAlgebra.Span.Basic

/-!
Replacing a prefix when the selected columns need only span a specified
target. The shared directions may remain deficient on the final word.
-/
namespace TargetBoundary

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {S T Q G S' : Submodule k V}

theorem boundary (S : Submodule k V) (ht : T ≤ Q) :
    (S ⊔ T) ⊓ Q = (S ⊓ Q) ⊔ T := by
  ext z
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h.1
    have hq : a ∈ Q := by
      simpa using Q.sub_mem h.2 (ht hb)
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, hq⟩, b, hb, rfl⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨Submodule.mem_sup.mpr ⟨a, ha.1, b, hb, rfl⟩, Q.add_mem ha.2 (ht hb)⟩

theorem later (ht : T ≤ Q) (hw : G ≤ Q)
    (e : (S ⊓ Q) ⊔ T = (S' ⊓ Q) ⊔ T) :
    (S ⊔ T) ⊓ G = (S' ⊔ T) ⊓ G := by
  calc
    _ = ((S ⊔ T) ⊓ Q) ⊓ G := by rw [inf_assoc, inf_eq_right.mpr hw]
    _ = ((S' ⊔ T) ⊓ Q) ⊓ G := by rw [boundary S ht, boundary S' ht, e]
    _ = _ := by rw [inf_assoc, inf_eq_right.mpr hw]

/-- A matched residue gives a decomposition using the same right part.
    It suffices to check this on generators of the target space. -/
theorem survives (ht : T ≤ Q)
    (e : (S ⊓ Q) ⊔ T = (S' ⊓ Q) ⊔ T)
    (g : G ≤ (S ⊓ Q) ⊔ T)
    {B : Set V} (ok : Submodule.span k B ≤ S ⊔ T)
    (key : ∀ x ∈ B, ∃ y ∈ Q, x-y ∈ S ⊔ G ∧ x-y ∈ S' ⊔ G) :
    Submodule.span k B ≤ S' ⊔ T := by
  have sg : G ≤ S ⊔ T := g.trans (sup_le_sup_right inf_le_left T)
  have sg' : G ≤ S' ⊔ T :=
    (g.trans (le_of_eq e)).trans (sup_le_sup_right inf_le_left T)
  refine Submodule.span_le.mpr ?_
  intro x hx
  obtain ⟨y, hy, p, q⟩ := key x hx
  have xy : x-y ∈ S ⊔ T := (sup_le le_sup_left sg) p
  have xy' : x-y ∈ S' ⊔ T := (sup_le le_sup_left sg') q
  have yst : y ∈ S ⊔ T := by
    simpa using (S ⊔ T).sub_mem (ok (Submodule.subset_span hx)) xy
  have yz : y ∈ (S ⊔ T) ⊓ Q := ⟨yst, hy⟩
  rw [boundary S ht, e, ← boundary S' ht] at yz
  simpa using (S' ⊔ T).add_mem xy' yz.1

#print axioms boundary
#print axioms later
#print axioms survives
end TargetBoundary
