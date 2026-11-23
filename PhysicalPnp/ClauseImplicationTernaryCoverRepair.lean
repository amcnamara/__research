import PhysicalPnp.ClauseImplicationTernaryCoverRead
import PhysicalPnp.ClauseRenamedRepair

/-! Contract equality cycles found in the directed projections of actual
local tables. The application returns a concrete six-bit vector and checks
it against all seven original ternary clauses. -/
namespace PhysicalPnp.ClauseImplicationTernaryCover

open ClauseLocalAffine (Bits Block)
open ClauseLocalBlocks (groups Narrow)
open LocalReferenceSpin (Formula)
open ClauseEqualityQuotient (Agrees Labels compile quotient)
open GroundReadoutTernary (Table)
open private restore from PhysicalPnp.GroundReadoutTernary

def pairs (F : Formula n) : List (Fin n × Fin n) :=
  let es := detect F
  es.filter fun e=>ClauseImplicationTriangles.returns es e.1 e.2

theorem pairs_agree (F : Formula n) (small : Narrow F) (x : Bits n) (sat : F.eval x=true) :
    Agrees (pairs F) x := by
  intro i j mem
  obtain ⟨a,route⟩ := List.mem_filter.mp mem
  obtain ⟨k,b,c⟩ := (ClauseImplicationTriangles.returns_iff (detect F) i j).mp route
  exact Bool.eq_iff_iff.mpr ⟨detect_sound F small x sat _ _ a,
    (detect_sound F small x sat _ _ c).comp (detect_sound F small x sat _ _ b)⟩

theorem quotient_models (F : Formula n) (small : Narrow F) :
    (∃x,(quotient (pairs F) F).eval x=true) ↔ ∃x,F.eval x=true :=
  ClauseEqualityQuotient.sat_of_entailed _ F (pairs_agree F small)

def repair (F : Formula n) : Option (Vector Bool n) :=
  let r := compile (pairs F)
  (ClauseRenamedRepair.run F r (F.relabel r.get)).value

theorem repair_sound (F : Formula n) (v : Vector Bool n) (hit : repair F=some v) : F.eval v.get=true :=
  ClauseRenamedRepair.sound _ _ _ _ hit

/-- An equivalent ordered enumeration lets the kernel compute the tiny
example using ordinary inductive list recursion. -/
private def coords (s : Finset (Fin n)) := (List.finRange n).filter (fun i=>decide (i∈s))

private theorem sort_coords (s : Finset (Fin n)) : s.sort (·≤·)=coords s := by
  apply List.eq_of_perm_of_sorted (r := (·≤·))
  · apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup ..)
      ((List.nodup_finRange _).sublist List.filter_sublist)
    ext i
    simp [coords]
  · exact s.sort_sorted _
  · exact (List.pairwise_le_finRange _).sublist List.filter_sublist

private def tab (a : List (Fin n)) (nd : a.Nodup) (small : a.length≤3) (F : Formula n) : Block n :=
  ⟨a,nd,small,Table.make a.length (fun y=>F.eval (restore a y))⟩

private theorem tab_eq {a b : List (Fin n)} (eq : a=b) (x y u v) (F : Formula n) :
    tab a x y F=tab b u v F := by subst b; rfl

private def mounted (ts : List (ClauseLocalBlocks.Tagged n)) (s : Finset (Fin n)) :=
  if sm : s.card≤3 then some (tab (coords s)
    ((List.nodup_finRange _).sublist List.filter_sublist)
    (by rw [←sort_coords,Finset.length_sort]; exact sm) (ClauseLocalBlocks.bucket ts s))
  else none

private theorem groups_kernel (F : Formula n) : groups F=
    (ClauseLocalBlocks.keys (ClauseLocalBlocks.label F)).filterMap (mounted (ClauseLocalBlocks.label F)) := by
  apply congrArg (fun f=>(ClauseLocalBlocks.keys (ClauseLocalBlocks.label F)).filterMap f)
  funext s
  unfold ClauseLocalBlocks.mounted mounted
  split
  · exact congrArg some (tab_eq (sort_coords s) _ _ _ _ _)
  · rfl

def ringEdges : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,0)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem detected_control : detect control=ringEdges := by
  unfold detect
  rw [groups_kernel]
  decide +kernel

theorem pairs_control : pairs control=ringEdges := by
  unfold pairs
  rw [detected_control]
  decide +kernel

def labels : Labels 6 := #v[0,0,0,3,4,5]

theorem labels_control : compile (pairs control)=labels := by
  rw [pairs_control]
  decide +kernel

def witness : Vector Bool 6 := #v[true,true,true,false,false,false]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem recovered : repair control=some witness := by
  unfold repair
  rw [labels_control]
  simp only [ClauseRenamedRepair.run,ClauseLocalBlocks.organizeAs_value]
  rw [show ClauseLocalBlocks.fits (control.relabel labels.get)=true by decide +kernel]
  simp only [if_true]
  unfold ClauseRenamedRepair.finish
  rw [groups_kernel]
  decide +kernel

theorem checked : control.eval witness.get=true := repair_sound control witness recovered

theorem improving :
    IsingImprovement.weight control (EqualityChainCut.candidate control witness.get)= -2 := by
  simp [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr checked]

end PhysicalPnp.ClauseImplicationTernaryCover
