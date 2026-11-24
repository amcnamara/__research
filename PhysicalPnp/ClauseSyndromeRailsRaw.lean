import PhysicalPnp.ClauseSyndromeRails
import PhysicalPnp.ClauseSyndromeCycle
import PhysicalPnp.ClauseMatchedPairsSyndromeBackend

/-! The linear repair runs on the same syndrome records that the raw SAT reader
receives. A large ring clears its first Gaussian pass in any cell order,
even when no small block certifies its full local span. -/
namespace PhysicalPnp.ClauseSyndrome.Rails

open scoped symmDiff
open ClauseMatchedPairs.Syndrome

theorem any_cycle_order (n : ℕ) (ids : List (Fin (n+1))) (all : ∀i,i∈ids) (t : Signal (n+1)) :
    t∈span ((ids.map Cycle.cell).map Cell.left) := by
  induction t using Finset.induction_on with
  | empty=>exact zero_span _
  | @insert i t fresh ih=>
    have gen : ({i} : Signal (n+1))∈(ids.map Cycle.cell).map Cell.left :=
      List.mem_map.mpr ⟨Cycle.cell i,List.mem_map.mpr ⟨i,all i,rfl⟩,rfl⟩
    have hit := span_add _ _ _ (generator _ _ gen) ih
    have eq : ({i} : Signal (n+1)) ∆ t=insert i t := by
      ext j
      by_cases same : j=i
      · subst j; simp [Finset.mem_symmDiff,fresh]
      · simp [Finset.mem_symmDiff,same]
    rwa [eq] at hit

theorem cycle_first (n : ℕ) (gs : List (List (Cell (n+1)))) (ids : List (Fin (n+1)))
    (all : ∀i,i∈ids) (order : gs.flatten=ids.map Cycle.cell) (t : Signal (n+1)) :
    ∃ks,write (fixed gs.flatten false) t=some ks ∧ tryBoth gs t=some ks ∧ reading gs.flatten ks=some t := by
  apply no_search
  rw [order]
  exact any_cycle_order n ids all t

def backend : Backend where
  run := tryBoth
  sound := tryBoth_sound
  complete := tryBoth_complete

def rawWith (plan : Planner) := readUsing backend plan

def raw := rawWith (fun p=>defaultPlan p.formula)

theorem checked (v mask : Word) (found : raw v=some mask) : BinarySATVerifier.accepts v mask=true :=
  using_checked _ _ _ _ found

theorem raw_complete (v : Word) : (raw v).isSome=true ↔ HistoryCNF.BinarySAT v :=
  using_complete _ _ v

end PhysicalPnp.ClauseSyndrome.Rails
