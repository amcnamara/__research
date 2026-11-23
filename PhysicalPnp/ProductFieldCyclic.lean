import PhysicalPnp.ProductFieldBank
import PhysicalPnp.ClauseProductMean
import PhysicalPnp.CyclicUnitFormula

/-! A literal-majority circuit can program robust finite one-site fields
for the connected three-CNF controls. Independent of how the fields are
stored, the sharp finite control budgets apply to this public family. -/

namespace PhysicalPnp.ProductFieldCyclic

open LocalReferenceSpin (Formula)
open ProductFieldBank (Bits Fields Valid loss cost individual pair)
open ClauseProductMean (mean)

def units (w : Bits n) : Formula n := List.ofFn fun i => [(i,w i)]

theorem unit_mean (w : Bits n) (p : Fields n) : mean (units w) p=cost p w := by
  rw [mean,units,List.map_ofFn,List.sum_ofFn,cost]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,ClauseProductMean.unit]
  cases w i <;> simp [ClauseProductMean.bitMass,loss]

private theorem unit_energy (w a : Bits n) :
    EqualityChainCut.violations (units w) a=SpectralUnitLower.badCount n (fun i => a i==w i) := by
  have rows (is : List (Fin n)) : EqualityChainCut.violations (is.map (fun i => [(i,w i)])) a =
      (is.map (fun i => a i==w i)).count false := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases x : a i <;> cases y : w i <;>
        simp [EqualityChainCut.violations,Std.Sat.CNF.Clause.eval,x,y,List.count_cons] at ih ⊢ <;> omega
  simpa only [units,SpectralUnitLower.badCount,List.ofFn_eq_map] using rows (List.finRange n)

theorem mean_eq (w : Bits n) (p : Fields n) : mean (CyclicUnitFormula.signed w) p=cost p w := by
  rw [←unit_mean,ClauseProductMean.mean_eq,ClauseProductMean.mean_eq]
  simp only [CyclicUnitFormula.violations,unit_energy]

def fromClauses (F : Formula n) : Fields n := individual (CyclicUnitFormula.majority F)

theorem programs (w : Bits n) : Valid (fromClauses (CyclicUnitFormula.signed w)) ∧
    mean (CyclicUnitFormula.signed w) (fromClauses (CyclicUnitFormula.signed w))<1/2 := by
  rw [fromClauses,CyclicUnitFormula.majority_recovers,mean_eq]
  exact ⟨ProductFieldBank.individual_valid w,ProductFieldBank.individual_score w⟩

def budgets (n : ℕ) (r : ℚ) : Set ℕ := {k | ∃ bank : Bits k→Fields n,
  (∀ s,Valid (bank s)) ∧ ∀ w, ∃ s, mean (CyclicUnitFormula.signed w) (bank s)<r}

theorem optimal_settings (n : ℕ) :
    IsLeast (budgets (n+1) 1) n ∧ IsLeast (budgets n (1/2)) n := by
  simpa only [budgets,ProductFieldBank.budgets,ProductFieldBank.Covers,mean_eq] using ProductFieldBank.sharp n

end PhysicalPnp.ProductFieldCyclic
