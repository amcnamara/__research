import PhysicalPnp.ClauseSyndromeIndependentSolver
import PhysicalPnp.ClauseMatchedPairsSyndromeBackend

/-! The independent-column fast path can be installed before the general
matched-pair solver without changing its raw file format or witness verifier. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open ClauseMatchedPairs.Syndrome (Backend Planner readUsing)

def backend : Backend where
  run := withFallback
  sound := fallback_sound
  complete := fallback_complete

def read (planner : Planner) (w : Word) := readUsing backend planner w

theorem raw_checked (planner : Planner) (w ks : Word) (ok : read planner w=some ks) :
    BinarySATVerifier.accepts w ks=true :=
  ClauseMatchedPairs.Syndrome.using_checked backend planner w ks ok

theorem raw_complete (planner : Planner) (w : Word) :
    (read planner w).isSome=true ↔ HistoryCNF.BinarySAT w :=
  ClauseMatchedPairs.Syndrome.using_complete backend planner w

end PhysicalPnp.ClauseSyndrome.Independent
