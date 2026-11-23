import PhysicalPnp.WarmCavityGraphSize
import PhysicalPnp.WarmCavityGraphPinned

/-! Compiling a pin pattern emits at most one record per public bond. Its
primitive integer coefficients remain bounded by four at every depth. -/

namespace PhysicalPnp.WarmCavityGraph

variable {V : Type*} [DecidableEq V]

theorem emitted_length (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J) :
    (emitted G pins fixed e).length ≤ 1 := by
  by_cases l : G.left e∈pins <;> by_cases r : G.right e∈pins <;> simp [emitted,l,r]

theorem emitted_small (G : SignedCut.Network V J) (pins : Finset V) (fixed : Spins V) (e : J) :
    Small (emitted G pins fixed e) := by
  by_cases l : G.left e∈pins <;> by_cases r : G.right e∈pins <;>
    simp [Small,emitted,l,r,SmallTerm,edgeField,weight_le_four]

theorem pinned_length (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V) :
    (pinnedGraph G pins fixed).length ≤ m := by
  rw [pinnedGraph,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simpa only [Function.comp_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun e _ => emitted_length G pins fixed e)

theorem pinned_small (G : SignedCut.Network V (Fin m)) (pins : Finset V) (fixed : Spins V) :
    Small (pinnedGraph G pins fixed) := by
  intro t ht
  obtain ⟨l,hl,ht⟩ := List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  exact emitted_small G pins fixed i t ht

end PhysicalPnp.WarmCavityGraph
