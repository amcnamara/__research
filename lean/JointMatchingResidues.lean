import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.Abel

namespace JointMatchingResidues

theorem live_subtype {G : Type} [AddCommGroup G]
    (U V : AddSubgroup G) (target : G) (x₀ : G)
    (h : target - x₀ ∈ U) (k : x₀ ∈ V) :
    Nonempty ({x : G // target - x ∈ U ∧ x ∈ V} ↪ ↥(U ⊓ V)) := by
  refine ⟨⟨fun x => ⟨x.val - x₀, ?_⟩, ?_⟩⟩
  · refine ⟨?_, V.sub_mem x.property.2 k⟩
    have r := U.sub_mem h x.property.1
    rwa [show target - x₀ - (target - x.val) = x.val - x₀ by abel] at r
  · intro x y eq
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val eq))

theorem signed_charge :
    ∀ a b c : Bool, (a || b || c) = true ↔
      ∃ u v : Bool, (a.toNat + b.toNat + c.toNat + u.toNat + v.toNat + 2) % 5 = 0 := by
  decide

#print axioms live_subtype
#print axioms signed_charge

end JointMatchingResidues
