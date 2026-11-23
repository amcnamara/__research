import PhysicalPnp.ClauseWalshTemplateCost
import PhysicalPnp.ClauseTriplePins

/-! When the query is known while the original clauses are available,
the maximal assignment compatible with negative pins solves every
positive CNF. Charge every pin-name comparison and each input record. -/

namespace PhysicalPnp.ClausePinScan

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open private member member_spec from PhysicalPnp.ClauseWalshTemplateCost

def assignment [DecidableEq α] (pins : List α) (v : α) := decide (v∉pins)

def solveClause [DecidableEq α] (pins : List α) : CNF.Clause α→Meter Bool
  | [] => ⟨false,0⟩
  | (v,b)::rest =>
    let found := member v pins
    if (!found.value) == b then ⟨true,found.work+1⟩ else
      let tail := solveClause pins rest
      ⟨tail.value,found.work+1+tail.work⟩

def solve [DecidableEq α] (pins : List α) : CNF α→Meter Bool
  | [] => ⟨true,0⟩
  | c::rest =>
    let row := solveClause pins c
    if row.value then
      let tail := solve pins rest
      ⟨tail.value,row.work+1+tail.work⟩
    else ⟨false,row.work+1⟩

private theorem clause_spec [DecidableEq α] (pins : List α) (c : CNF.Clause α) :
    (solveClause pins c).value=c.eval (assignment pins) ∧
      (solveClause pins c).work≤(pins.length+1)*c.length := by
  induction c with
  | nil => simp [solveClause,CNF.Clause.eval]
  | cons p rest ih =>
    rcases p with ⟨v,b⟩
    have found := member_spec v pins
    have bit : (!(member v pins).value)=assignment pins v := by
      apply Bool.eq_iff_iff.mpr
      simp [assignment,←found.1]
    simp only [solveClause,List.length_cons,Nat.mul_succ,CNF.Clause.eval,List.any_cons]
    split
    · rename_i pass
      rw [bit] at pass
      simp only [pass,Bool.true_or,true_and]
      omega
    · rename_i fail
      rw [bit] at fail
      have z := Bool.eq_false_iff.mpr fail
      simp only [z,Bool.false_or]
      exact ⟨ih.1,by omega⟩

theorem spec [DecidableEq α] (pins : List α) (F : CNF α) :
    (solve pins F).value=F.eval (assignment pins) ∧
      (solve pins F).work≤F.length+(pins.length+1)*(F.map List.length).sum := by
  induction F with
  | nil => simp [solve,CNF.eval]
  | cons c F ih =>
    obtain ⟨eq,bound⟩ := clause_spec pins c
    simp only [solve,CNF.eval_cons,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    split
    · rename_i pass
      rw [eq] at pass
      simp only [pass,Bool.true_and,ih.1,true_and]
      omega
    · rename_i fail
      rw [eq] at fail
      simp only [Bool.eq_false_iff.mpr fail,Bool.false_and,true_and]
      omega

theorem pinned_iff [DecidableEq α] (pins : List α) (F : CNF α)
    (positive : ∀c∈F,∀l∈c,l.2=true) :
    (solve pins F).value=true ↔ ∃x : α→Bool,(∀i∈pins,x i=false) ∧ F.eval x=true := by
  rw [(spec pins F).1]
  constructor
  · intro h
    exact ⟨assignment pins,fun i hi=>by simp [assignment,hi],h⟩
  · rintro ⟨x,pinned,pass⟩
    simp only [CNF.eval,List.all_eq_true] at pass ⊢
    intro c hc
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (pass c hc)
    have val : x l.1=true := (beq_iff_eq.mp hit).trans (positive c hc l hl)
    have free : l.1∉pins := fun hp=>Bool.noConfusion (val.symm.trans (pinned _ hp))
    exact List.any_eq_true.mpr ⟨l,hl,by simp [assignment,free,positive c hc l hl]⟩

/-- With the three queried names available, the explicit clause list can
be scanned using at most thirteen charged operations per installed clause. -/
theorem triple (P : ClauseTriplePins.Program n 3) (s : ClauseTriplePins.Position n 3) :
    let pins := s.val.sort (·≤·)
    let F := ClauseTriplePins.formula P
    ((solve pins F).value=true ↔ P s=false) ∧ (solve pins F).work≤13*F.length := by
  let pins := s.val.sort (·≤·)
  let F := ClauseTriplePins.formula P
  have size : pins.length=3 := by simp [pins,s.property]
  have literals : (F.map List.length).sum=3*F.length := by
    have rows : F.map List.length=List.replicate F.length 3 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.length_map ..,?_⟩
      intro j hj
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
      exact ClauseTriplePins.width P c hc
    rw [rows]
    simp [Nat.mul_comm]
  have cost := (spec pins F).2
  rw [size,literals] at cost
  change ((solve pins F).value=true ↔ P s=false) ∧ (solve pins F).work≤13*F.length
  refine ⟨?_,by omega⟩
  rw [pinned_iff pins F (ClauseTriplePins.positive P),←ClauseTriplePins.query_iff]
  simp only [ClauseTriplePins.Feasible,pins,Finset.mem_sort]
  exact exists_congr fun _=>and_comm

end PhysicalPnp.ClausePinScan
