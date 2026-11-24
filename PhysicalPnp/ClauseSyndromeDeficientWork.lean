import PhysicalPnp.ClauseSyndromeDeficientPruned
import PhysicalPnp.ClauseSyndromeIndependentIndexed

/-! Indexed search, support normalization and the final physical matching
for a public list of exclusions. Computing that list precedes this meter. -/
namespace PhysicalPnp.ClauseSyndrome.Deficient

open Independent (basis axisCells)
open Independent.Indexed (dictionary elimination)

/-- Allow three passes for collecting, reading and scattering coefficients.
Each position can scan a finite set or list of at most k or r indices. -/
def packing (r k : ℕ) := 32*(r+k+1)^3

def assignmentBudget (r m k : ℕ) :=
  dictionary r m+packing r k+elimination r k k (k^3)+Axis.Work.budget k m

def measure (cs : List (Cell r)) (bad : List (Signal (basis cs).length)) (t : Signal r) :
    Axis.Work.Run (Option (List Choice)) :=
  let xs:=basis cs
  let answer:=Avoid.report xs bad t
  match answer.value with
  | none=>⟨none,answer.work⟩
  | some u=>
    let normal:=ThinLabels.report xs u
    let physical:=Axis.Work.measure (axisCells cs) normal.value
    ⟨physical.value,answer.work+(dictionary r cs.length+packing r xs.length+
      elimination r xs.length normal.tests normal.updates+physical.work)⟩

theorem measure_value (cs : List (Cell r)) (bad : List (Signal (basis cs).length)) (t : Signal r) :
    (measure cs bad t).value=recover cs bad t := by
  unfold measure recover
  dsimp only
  cases h : (Avoid.report (basis cs) bad t).value with
  | none=>rfl
  | some u=>exact Axis.Work.value _ _

theorem measure_work (cs : List (Cell r)) (bad : List (Signal (basis cs).length)) (t : Signal r) :
    (measure cs bad t).work≤2^bad.length*(Avoid.budget r (basis cs).length+
      assignmentBudget r cs.length (basis cs).length) := by
  let xs:=basis cs
  have affine:=Avoid.report_work xs bad t
  have room:=Nat.le_mul_of_pos_left (assignmentBudget r cs.length xs.length) (Nat.two_pow_pos bad.length)
  rw [Nat.mul_add]
  change (measure cs bad t).work≤2^bad.length*Avoid.budget r xs.length+_
  unfold measure
  dsimp only
  cases h : (Avoid.report (basis cs) bad t).value with
  | none=>exact affine.trans (Nat.le_add_right _ _)
  | some u=>
    have normal:=ThinLabels.budgets xs u
    have card : u.card≤xs.length := by simpa using u.card_le_univ
    have tests := normal.1.le.trans card
    have updates := normal.2.1.trans (Nat.pow_le_pow_left card 3)
    have price : elimination r xs.length (ThinLabels.report xs u).tests (ThinLabels.report xs u).updates≤
        elimination r xs.length xs.length (xs.length^3) := by unfold elimination; gcongr
    have flow:=Axis.Work.bound (axisCells cs) (ThinLabels.report xs u).value
    simp only [Independent.axisCells,Independent.axisCellsWith,List.length_map] at flow
    exact Nat.add_le_add affine (le_trans (Nat.add_le_add (Nat.add_le_add_left price _) flow) room)

end PhysicalPnp.ClauseSyndrome.Deficient
