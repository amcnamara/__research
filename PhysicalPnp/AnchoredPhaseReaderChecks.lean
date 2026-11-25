import PhysicalPnp.AnchoredPhaseReaderGrid
import PhysicalPnp.AnchoredPhaseReaderWork

/-! Boundary cases and an explicitly satisfiable input where the partial
reader exhausts its one-site searches. -/
namespace PhysicalPnp.AnchoredPhaseReader
open Std.Sat (CNF)

def independentTriples : CNF (Fin 6) :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)],
   [(3,true),(4,true),(5,true)],[(3,false),(4,false),(5,false)]]

theorem independent_models : Models independentTriples := by
  exact ⟨fun i=>decide (i=0 ∨ i=3),by decide⟩

set_option maxRecDepth 12000 in
theorem independent_unknown : read (HistoryCNF.serialize independentTriples)=none := by
  rw [read,raw,HistoryCNF.parse_serialize]; decide

theorem empty_cases : read []=some false ∧ read (HistoryCNF.serialize ([] : CNF (Fin 0)))=some true ∧
    read (HistoryCNF.serialize ([[]] : CNF (Fin 0)))=some false := by
  refine ⟨by decide,?_,?_⟩ <;> rw [read,raw,HistoryCNF.parse_serialize] <;> decide

theorem unit_conflict : read (HistoryCNF.serialize ([[(0,false)],[(0,true)]] : CNF (Fin 1)))=some false := by
  rw [read,raw,HistoryCNF.parse_serialize]; decide

end PhysicalPnp.AnchoredPhaseReader
