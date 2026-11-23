import PhysicalPnp.ClauseRepairRaw

/-! Two overlapping equalities force the inputs to a positive OR to agree.
The original local hull admits all-zero. Testing the OR rows for extension
removes its two off-diagonal rows and leaves one global witness. -/

namespace PhysicalPnp.ClauseAffineFilterControl

open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits)
open ClauseLocalBlocks (groups)
open private restore from PhysicalPnp.GroundReadoutTernary

def either : Formula 3 := [[(0,true),(1,true)]]
def tied : Formula 3 := either ++
  [[(0,false),(2,true)],[(2,false),(0,true)],[(2,false),(1,true)],[(1,false),(2,true)]]

theorem witness (x : Bits 3) : tied.eval x=true ↔ x=fun _=>true := by
  revert x
  decide

private def answer (v : Option (Bits n)) : Option (List Bool) := v.map List.ofFn

/- The public front end uses a well-founded merge sort. For kernel
evaluation on three sites, compute its identical increasing list by filtering. -/
private def coords (s : Finset (Fin 3)) := (List.finRange 3).filter (fun i=>decide (i∈s))

private theorem sort_coords (s : Finset (Fin 3)) : s.sort (·≤·)=coords s := by
  apply List.eq_of_perm_of_sorted (r := (·≤·))
  · apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup ..)
      ((List.nodup_finRange 3).sublist List.filter_sublist)
    ext i
    simp [coords]
  · exact s.sort_sorted _
  · exact (List.pairwise_le_finRange 3).sublist List.filter_sublist

private def tab (a : List (Fin 3)) (nd : a.Nodup) (small : a.length≤3) (F : Formula 3) :
    ClauseLocalAffine.Block 3 :=
  ⟨a,nd,small,GroundReadoutTernary.Table.make a.length (fun y=>F.eval (restore a y))⟩

private theorem tab_eq {a b : List (Fin 3)} (eq : a=b) (x y u v) (F : Formula 3) :
    tab a x y F=tab b u v F := by subst b; rfl

private def mounted (ts : List (ClauseLocalBlocks.Tagged 3)) (s : Finset (Fin 3)) :=
  if sm : s.card≤3 then some (tab (coords s)
    ((List.nodup_finRange 3).sublist List.filter_sublist)
    (by rw [←sort_coords,Finset.length_sort]; exact sm) (ClauseLocalBlocks.bucket ts s))
  else none

private theorem for_kernel (F : Formula 3) : groups F=
    (ClauseLocalBlocks.keys (ClauseLocalBlocks.label F)).filterMap (mounted (ClauseLocalBlocks.label F)) := by
  apply congrArg (fun f=>(ClauseLocalBlocks.keys (ClauseLocalBlocks.label F)).filterMap f)
  funext s
  unfold ClauseLocalBlocks.mounted mounted
  split
  · exact congrArg some (tab_eq (sort_coords s) _ _ _ _ _)
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem original_misses : (ClauseLocalAffine.solve (groups tied)).isSome=false := by
  rw [for_kernel]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem repaired : answer (ClauseAffineFilter.solve (groups tied))=some [true,true,true] := by
  rw [for_kernel]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem survives : (ClauseAffineFilter.solve (groups either)).isSome=false ∧
    either.eval (fun _=>true)=true := by
  rw [for_kernel]
  decide +kernel

end PhysicalPnp.ClauseAffineFilterControl
