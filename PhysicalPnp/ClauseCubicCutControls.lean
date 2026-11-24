import PhysicalPnp.ClauseCubicCutFormula
import PhysicalPnp.ClauseCubicGaugeFormula

/-! The core forbids all nonzero words in three bits. Its violation energy
is Boolean OR, with cubic coefficient +1 and all three pair coefficients
−1. The auxiliary creates three positive pairs that cancel these precisely.
The last unit changes whether the unique source model is permitted. -/
namespace PhysicalPnp.ClauseCubicCut

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (coeff table)

def positiveCore : Formula 3 := [
  [(0,false),(1,true),(2,true)],[(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,false)],
  [(0,false),(1,false),(2,true)],[(0,false),(1,true),(2,false)],[(0,true),(1,false),(2,false)],
  [(0,false),(1,false),(2,false)]]

def opposed (yes : Bool) : Formula 3 := positiveCore++[[(0,!yes)]]

theorem positive_shape : ∀b : Bool, let g:=compile (opposed b)
    g.triples=[⟨0,1,2,1⟩] ∧ (∀s∈[({0,1}:Finset (Fin 3)),{0,2},{1,2}],coeff g.base s=(-1) ∧ coeff (adjusted g) s=0) ∧
    recognize g=true ∧ ClauseQuadratic.recognize (opposed b)=false := by decide +kernel

theorem opposed_models : ∀(yes : Bool) (x : Fin 3→Bool),
    (opposed yes).eval x=true ↔ yes=true ∧ ∀i,x i=false := by decide +kernel

theorem opposed_decision (yes : Bool) :
    (opposed yes).eval (assignment (opposed yes))=true ↔ yes=true := by
  rw [decision _ (positive_shape yes).2.2.1]
  exact ⟨fun ⟨x,h⟩=>((opposed_models _ _).mp h).1,
    fun h=>⟨fun _=>false,(opposed_models _ _).mpr ⟨h,fun _=>rfl⟩⟩⟩

theorem opposed_reject : solve (opposed false)=.unsat :=
  (reported_unsat _ (positive_shape false).2.2.1).mpr (by rintro ⟨x,h⟩; exact Bool.noConfusion ((opposed_models _ _).mp h).1)

theorem opposed_witness : ∃x,solve (opposed true)=.found x ∧ ∀i,x i=false := by
  have yes:=(opposed_decision true).mpr rfl
  refine ⟨assignment (opposed true),?_,((opposed_models _ _).mp yes).2⟩
  change (if (opposed true).eval (assignment (opposed true)) then _ else _) = _
  rw [if_pos yes]
  rfl

/-- A genuinely negative cubic comes from complementing all source sites
in the preceding seven clauses. Its minimum occurs only at all true. -/
def negativeCore : Formula 3 := ClauseSparseEliminate.gauge (fun _=>true) positiveCore

theorem negative_shape : (compile negativeCore).triples=[⟨0,1,2,-1⟩] ∧
    recognized negativeCore=true ∧ ∀x : Fin 3→Bool,negativeCore.eval x=true ↔ ∀i,x i=true := by
  decide +kernel

end PhysicalPnp.ClauseCubicCut
