import PhysicalPnp.VerifierMaskHornGraph
import PhysicalPnp.VerifierCoverTypes

/-! Every signed variable supplies a disjoint complement edge of unit LP
cost. Measured in doubled half-cover units the common root optimum is
exactly twice the number of variables, including formulas with loops. -/
namespace PhysicalPnp.VerifierMaskHornGraph

open Std.Sat VerifierCoverRelax
open scoped BigOperators

theorem numbered_matching (F : CNF (Fin v)) (i : Fin v) :
    (numbering v (i,false),numbering v (i,true))∈numberedEdges F :=
  List.mem_map.mpr ⟨_,matching F i,rfl⟩

theorem numbered_half_lower (F : CNF (Fin v)) {pins : Pins (v*2)} (u : Half (v*2))
    (ok : Feasible (numberedEdges F) pins u) : 2*v≤cost u := by
  calc
    2*v = ∑ _ : Fin v,(2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑i : Fin v,((u (numbering v (i,false))).val+(u (numbering v (i,true))).val) :=
      Finset.sum_le_sum (fun i _=>ok.1 _ (numbered_matching F i))
    _ = cost u := by
      unfold cost
      rw [←(numbering v).sum_comp (fun i=>(u i).val),Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,add_comm]

theorem root_half (F : CNF (Fin v)) : Feasible (numberedEdges F) (fun _=>none) (fun _=>1) ∧
    cost (fun _ : Fin (v*2)=>(1 : Fin 3))=2*v := by
  refine ⟨⟨fun _ _=>by change 2≤1+1; decide,by simp⟩,?_⟩
  simp [cost,Nat.mul_comm]

private theorem row_square (c : CNF.Clause (Fin v)) : (rowEdges c).length≤c.length^2 := by
  induction c with
  | nil=>simp [rowEdges]
  | cons l ls ih=>simp only [rowEdges,List.length_append,List.length_map,List.length_cons]; nlinarith

private theorem pair_budget (F : CNF (Fin v)) : (F.flatMap rowEdges).length≤(F.map List.length).sum^2 := by
  induction F with
  | nil=>simp
  | cons c cs ih=>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    have := row_square c
    nlinarith [Nat.zero_le (c.length*(cs.map List.length).sum)]

theorem raw_graph_size (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p) :
    p.names.length*2 ≤ 2*x.length ∧ (numberedEdges p.formula).length≤x.length+x.length^2 := by
  obtain ⟨vars,bits⟩:=SpectralRawFormula.parse_budget x p parsed
  have count : (p.formula.map List.length).sum≤x.length := by omega
  have k:=pair_budget p.formula
  have sq:=Nat.pow_le_pow_left count 2
  simp only [numberedEdges,List.length_map,edges,List.length_append,List.length_finRange]
  omega

end PhysicalPnp.VerifierMaskHornGraph
