import Mathlib

open Module
namespace OneDimensionBetweenTwoParts

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  (U V : Submodule K E) (f : E →ₗ[K] E)

/-- Quotienting by the true intersection separates the two parts. -/
theorem separate (h : LinearMap.ker f = U ⊓ V) :
    Disjoint (U.map f) (V.map f) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨a,ha,hax⟩ := hx.1
  obtain ⟨b,hb,hbx⟩ := hx.2
  have z : a-b ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (by
    rw [map_sub,hax,hbx,sub_self])
  rw [h] at z
  have hav : a ∈ V := by
    simpa only [sub_add_cancel] using V.add_mem z.2 hb
  have hz : a ∈ LinearMap.ker f := by rw [h]; exact ⟨ha,hav⟩
  change x = 0
  exact hax.symm.trans (LinearMap.mem_ker.mp hz)

/-- Assigning whole direct summands in a one-dimensional quotient costs
    at most one dimension in the original representation. -/
theorem originalCost [FiniteDimensional K E]
    (cap : finrank K (LinearMap.ker f) ≤ 1)
    (split : Disjoint (U.map f) (V.map f)) :
    finrank K U + finrank K V ≤ finrank K (U ⊔ V : Submodule K E) + 1 := by
  have incl : U ⊓ V ≤ LinearMap.ker f := by
    intro x hx
    have hx' : f x ∈ U.map f ⊓ V.map f :=
      ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
    rw [split.eq_bot] at hx'
    change f x = 0 at hx'
    exact LinearMap.mem_ker.mpr hx'
  rw [← Submodule.finrank_sup_add_finrank_inf_eq U V]
  exact Nat.add_le_add_left ((Submodule.finrank_mono incl).trans cap) _

end OneDimensionBetweenTwoParts

#print axioms OneDimensionBetweenTwoParts.separate
#print axioms OneDimensionBetweenTwoParts.originalCost
