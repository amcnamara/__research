import PhysicalPnp.ClauseDecisionMassRaw

/-! A fixed eight-state ordinary tape machine reads the matched physical
inputs in eight transitions. It reaches the changed public sign through
the serialized clauses and uses no readout of a model count. -/

namespace PhysicalPnp.ClauseDecisionMass.Family

open RobustWitness (Formula)

def reader : Machine where
  extraStates:=7
  workSymbols:=0
  transition q symbol:=
    if q=7 then ⟨.stay,.halt (match symbol with | .inl (.bit b)=> !b | _=>false),symbol⟩
    else ⟨.right,.live (q+1),symbol⟩

private theorem position (b : Bool) (tail : Word) :
    (reader.run (reader.initial ([true,true,false,false,false,true,true,b]++tail) []) 8).control=
      .halt (!b) := by rfl

theorem native (F : Formula n) (tag : Bool) :
    (reader.run (reader.initial (file F tag) []) 8).control=.halt tag := by
  rw [spelling]
  exact (position (!tag) _).trans (by simp)

theorem native_verdict (F : Formula n) (tag : Bool) :
    (reader.run (reader.initial (file F tag) []) 8).control=.halt true ↔ HistoryCNF.BinarySAT (file F tag) := by
  rw [native,file_sat]
  simp

end PhysicalPnp.ClauseDecisionMass.Family
