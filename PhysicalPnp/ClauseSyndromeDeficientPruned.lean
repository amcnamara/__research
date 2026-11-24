import PhysicalPnp.ClauseSyndromeDeficientReader
import PhysicalPnp.ClauseSyndromeDeficientTable
import PhysicalPnp.ClauseSyndromeThinLabels
import PhysicalPnp.ClauseSyndromeAvoidWork

/-! Retain exactly the deficient components whose physical labels are linearly
independent. A word recovered with the shorter list can be thinned, matched
to the physical switches, and replayed at the original target. -/
namespace PhysicalPnp.ClauseSyndrome.Deficient

open Independent (basis axisCells)

def restrictions (cs : List (Cell r)) := (report (axisCells cs)).value

theorem restrictions_eq (cs : List (Cell r)) : restrictions cs=forbidden cs :=
  value (axisCells cs) (Independent.aligned cs)

def effective (cs : List (Cell r)) := ThinLabels.remaining (basis cs) (restrictions cs)

theorem effective_board (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃u, Avoid.Valid (basis cs) (effective cs) t u := by
  rw [effective,ThinLabels.filter_iff,restrictions_eq]
  exact board cs t

/-- This version takes the already prepared list, so a caller measuring its
length for scheduling may reuse it for the search. -/
def recover (cs : List (Cell r)) (bad : List (Signal (basis cs).length)) (t : Signal r) :=
  ((Avoid.report (basis cs) bad t).value).bind fun u=>
    assemble cs (ThinLabels.normalize (basis cs) u)

def prunedSolve (cs : List (Cell r)) (t : Signal r) := recover cs (effective cs) t

theorem pruned_sound (cs : List (Cell r)) (t : Signal r) (ks : List Choice)
    (ok : prunedSolve cs t=some ks) : reading cs ks=some t := by
  obtain ⟨u,h,assembledWord⟩ := Option.bind_eq_some_iff.mp ok
  have safe := ThinLabels.restore_valid (basis cs) (restrictions cs) t u (Avoid.sound _ _ _ u h)
  exact assembled cs t _ ks safe.1 assembledWord

theorem pruned_complete (cs : List (Cell r)) (t : Signal r) : (prunedSolve cs t).isSome=true ↔ t∈outputs cs := by
  constructor
  · intro found
    obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp found
    exact (reachable ..).mpr ⟨ks,pruned_sound cs t ks h⟩
  · intro hit
    obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp ((Avoid.complete ..).mpr ((effective_board ..).mp hit))
    have safe := ThinLabels.restore_valid (basis cs) (restrictions cs) t u (Avoid.sound _ _ _ u h)
    rw [restrictions_eq] at safe
    simpa only [prunedSolve,recover,Avoid.report_value,h,Option.bind_some] using
      (assignable cs _).mpr safe.2

theorem effective_size (cs : List (Cell r)) :
    (effective cs).length≤(forbidden cs).length ∧ (forbidden cs).length≤(basis cs).length+1 := by
  refine ⟨?_,count_bound _⟩
  simpa only [effective,ThinLabels.remaining,restrictions_eq] using
    List.length_filter_le (fun C=> !ThinLabels.dependentBlock (basis cs) C) (restrictions cs)

/-- These meters cover the affine search. Table construction, testing each
block for dependence, normalization, and one matching are polynomial stages. -/
theorem search_bounds (cs : List (Cell r)) (t : Signal r) :
    (Avoid.report (basis cs) (effective cs) t).fits≤((basis cs).length+1)*2^(effective cs).length ∧
    (Avoid.report (basis cs) (effective cs) t).work≤2^(effective cs).length*Avoid.budget r (basis cs).length :=
  ⟨Avoid.report_fits ..,Avoid.report_work ..⟩

end PhysicalPnp.ClauseSyndrome.Deficient
