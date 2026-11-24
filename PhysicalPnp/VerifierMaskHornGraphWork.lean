import PhysicalPnp.VerifierMaskHornGraphBudget
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Direct record writer for the numbered signed-literal graph. A tail
argument shares the already written suffix; no intermediate edge list is
copied. The meter counts indexed list accesses, constant-width-in-words
address arithmetic and pair writes. It starts after the dense parser. -/
namespace PhysicalPnp.VerifierMaskHornGraph

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open private pair_budget from PhysicalPnp.VerifierMaskHornGraphBudget

theorem numbering_val (i : Fin v) (b : Bool) : (numbering v (i,b)).val=b.toNat+2*i.val := by
  cases b <;> rfl

private abbrev Records (v : ℕ) := List (Fin (v*2) × Fin (v*2))

private def address (e : Edge v) := (numbering v e.1,numbering v e.2)

private def fromOne (i : Fin (v*2)) : List (Vertex v) → Records v → Meter (Records v)
  | [],out=>⟨out,1⟩
  | l::ls,out=>
    let r:=fromOne i ls out
    ⟨(i,numbering v l)::r.value,r.work+8⟩

private def fromRow : CNF.Clause (Fin v) → Records v → Meter (Records v)
  | [],out=>⟨out,1⟩
  | l::ls,out=>
    let tail:=fromRow ls out
    let first:=fromOne (numbering v l) ls tail.value
    ⟨first.value,tail.work+first.work+5⟩

private def fromRows : CNF (Fin v) → Records v → Meter (Records v)
  | [],out=>⟨out,1⟩
  | c::cs,out=>
    let tail:=fromRows cs out
    let first:=fromRow c tail.value
    ⟨first.value,tail.work+first.work+3⟩

private def fromVariables : List (Fin v) → Records v → Meter (Records v)
  | [],out=>⟨out,1⟩
  | i::is,out=>
    let rest:=fromVariables is out
    ⟨(numbering v (i,false),numbering v (i,true))::rest.value,rest.work+12⟩

def graphReport (F : CNF (Fin v)) : Meter (List (Fin (v*2) × Fin (v*2))) :=
  let rows:=fromRows F []
  let complete:=fromVariables (List.finRange v) rows.value
  ⟨complete.value,rows.work+complete.work+4*v+1⟩

private theorem one_value (i : Fin (v*2)) (ls : List (Vertex v)) (out : Records v) :
    (fromOne i ls out).value=ls.map (fun l=>(i,numbering v l))++out := by
  induction ls with | nil=>rfl | cons l ls ih=>simp [fromOne,ih]

private theorem row_value (c : CNF.Clause (Fin v)) (out : Records v) :
    (fromRow c out).value=(rowEdges c).map address++out := by
  induction c with
  | nil=>rfl
  | cons l ls ih=>simp [fromRow,rowEdges,one_value,ih,List.map_map,address,Function.comp_def]

private theorem rows_value (F : CNF (Fin v)) (out : Records v) :
    (fromRows F out).value=(F.flatMap rowEdges).map address++out := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>simp [fromRows,row_value,ih]

private theorem variables_value (is : List (Fin v)) (out : Records v) :
    (fromVariables is out).value=is.map (fun i=>(numbering v (i,false),numbering v (i,true)))++out := by
  induction is with | nil=>rfl | cons i is ih=>simp [fromVariables,ih]

theorem graph_value (F : CNF (Fin v)) : (graphReport F).value=numberedEdges F := by
  simp [graphReport,variables_value,rows_value,numberedEdges,edges,List.map_map,address,Function.comp_def]

private theorem one_work (i : Fin (v*2)) (ls : List (Vertex v)) (out : Records v) :
    (fromOne i ls out).work=8*ls.length+1 := by
  induction ls with | nil=>rfl | cons l ls ih=>simp only [fromOne,List.length_cons,ih]; omega

private theorem row_work (c : CNF.Clause (Fin v)) (out : Records v) :
    (fromRow c out).work=8*(rowEdges c).length+6*c.length+1 := by
  induction c with
  | nil=>rfl
  | cons l ls ih=>simp only [fromRow,one_work,ih,rowEdges,List.length_append,List.length_map,List.length_cons]; omega

private theorem rows_work (F : CNF (Fin v)) (out : Records v) :
    (fromRows F out).work=8*(F.flatMap rowEdges).length+6*(F.map List.length).sum+4*F.length+1 := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>simp only [fromRows,row_work,ih,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons]; omega

private theorem variables_work (is : List (Fin v)) (out : Records v) :
    (fromVariables is out).work=12*is.length+1 := by
  induction is with | nil=>rfl | cons i is ih=>simp only [fromVariables,ih,List.length_cons]; omega

theorem graph_work (F : CNF (Fin v)) : (graphReport F).work=
    8*(F.flatMap rowEdges).length+6*(F.map List.length).sum+4*F.length+16*v+3 := by
  simp only [graphReport,rows_work,variables_work,List.length_finRange]
  omega

def graphBound (L : ℕ) := 8*L^2+26*L+3

theorem graph_raw_work (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p) :
    (graphReport p.formula).work≤graphBound x.length := by
  obtain ⟨vars,bits⟩:=SpectralRawFormula.parse_budget x p parsed
  have pair : (p.formula.flatMap rowEdges).length≤x.length^2 := by
    apply (pair_budget p.formula).trans
    exact Nat.pow_le_pow_left (by omega) _
  rw [graph_work,graphBound]
  omega

end PhysicalPnp.VerifierMaskHornGraph
