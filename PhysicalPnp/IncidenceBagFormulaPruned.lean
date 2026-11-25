import PhysicalPnp.IncidenceBagFormulaSetup
import PhysicalPnp.IncidenceBagWorkPrunedRate

/-! The original file is parsed and checked against the supplied chart before
building any dominance tables. K measures the largest table retained at one
node and W measures its chart's greatest live-variable-plus-live-clause width. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Work (Term Job)

def checkedPruned (x : Word) (t : Term 0 0) (names : Array ℕ) : Job (Option Bool) :=
  let ok:=validate x t names
  if ok.value then
    let r:=Work.Pruned.read t
    ⟨some r.value,ok.work+r.work+1⟩
  else ⟨none,ok.work+1⟩

theorem checkedPruned_value (x : Word) (t : Term 0 0) (names : Array ℕ) :
    (checkedPruned x t names).value=(checkedReport x t names).value := by
  cases check:(validate x t names).value <;>
    simp [checkedPruned,checkedReport,check,Work.read_value,Work.Pruned.read_value]

theorem checkedPruned_sound (x : Word) (t : Term 0 0) (names : Array ℕ) (b : Bool)
    (done : (checkedPruned x t names).value=some b) : b=HistoryCNF.binarySATLanguage x :=
  output_sound x t names b ((checkedPruned_value ..).symm.trans done)

theorem rejected_charge (x : Word) (t : Term 0 0) (names : Array ℕ) (bad : (validate x t names).value=false) :
    (checkedPruned x t names).value=none ∧ (checkedPruned x t names).work=(validate x t names).work+1 := by
  simp [checkedPruned,bad]

theorem checkedPruned_polynomial (x : Word) (t : Term 0 0) (names : Array ℕ) (w k : ℕ)
    (widthCap : Work.width t≤w) (kept : Examples.peak (Work.tree t)≤k) :
    let S:=extent x t names
    (checkedPruned x t names).work ≤ 1024*(S+2)^5+S*(440*(w+1)^3*(k+1)^4)+19 := by
  have prep:=validate_polynomial x t names
  have n:Work.nodes t≤extent x t names:=(stored_nodes_le t).trans (by unfold extent; omega)
  have data:=(Work.Pruned.polynomial t w k widthCap kept).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) 18)
  cases good:(validate x t names).value <;>
    simp only [checkedPruned,good,if_true,Bool.false_eq_true,if_false] <;> omega

end PhysicalPnp.IncidenceBag.Formula.Setup
