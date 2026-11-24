import PhysicalPnp.ClauseSparseEliminateSweep
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! An eager list implementation and its indexed work counter. Each
literal comparison, list cell, Boolean operation and dispatch has a
constant allowance. Constructing the one resolvent counts every copied
cell of its left operand. Dense variable indices are machine words in
this model. -/
namespace PhysicalPnp.ClauseSparseEliminate
open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
variable {α : Type*} [DecidableEq α]

private def probe (lit : α×Bool) : CNF.Clause α → Meter Bool
  | [] => ⟨false,1⟩
  | v::c => if v=lit then ⟨true,3⟩ else
      let t := probe lit c
      ⟨t.value,t.work+3⟩

private theorem probe_spec (lit : α×Bool) (c : CNF.Clause α) :
    (probe lit c).value=c.contains lit ∧ (probe lit c).work≤3*c.length+1 := by
  induction c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons l c ih =>
    by_cases eq : l=lit
    · subst l; simp [probe,List.contains_cons]; omega
    · constructor
      · simpa [probe,List.contains_cons,eq,Ne.symm eq] using ih.1
      · simp only [probe,if_neg eq,List.length_cons]; omega

private def removeReport (u : α) : CNF.Clause α → Meter (CNF.Clause α)
  | [] => ⟨[],1⟩
  | l::c =>
    let t := removeReport u c
    ⟨if l.1=u then t.value else l::t.value,t.work+3⟩

private theorem remove_spec (u : α) (c : CNF.Clause α) :
    (removeReport u c).value=strip u c ∧ (removeReport u c).work≤3*c.length+1 := by
  induction c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons l c ih =>
    constructor
    · by_cases eq : l.1=u <;> simp [removeReport,strip,eq] at ih ⊢ <;> exact ih.1
    · simp only [removeReport,List.length_cons]; omega

private def partReport (u : α) : CNF α → Meter (Bins α)
  | [] => ⟨empty,1⟩
  | c::F =>
    let p := probe (u,true) c
    let n := probe (u,false) c
    let r := removeReport u c
    let t := partReport u F
    ⟨match p.value,n.value with
      | true,true => t.value
      | true,false => {t.value with positive := r.value::t.value.positive}
      | false,true => {t.value with negative := r.value::t.value.negative}
      | false,false => {t.value with kept := r.value::t.value.kept},
      p.work+n.work+r.work+t.work+6⟩

private theorem part_value (u : α) (F : CNF α) : (partReport u F).value = bins u F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (partReport u (c::F)).value = insert u c (bins u F)
    simp only [partReport,insert,(probe_spec ..).1,(remove_spec ..).1,ih]
    cases c.contains (u,true) <;> cases c.contains (u,false) <;> rfl

private theorem part_work (u : α) (F : CNF α) : (partReport u F).work≤9*LocalCNF.records F+1 := by
  induction F with
  | nil => exact le_rfl
  | cons c F ih =>
    have p := (probe_spec (u,true) c).2
    have n := (probe_spec (u,false) c).2
    have r := (remove_spec u c).2
    change _ + _ + _ + (partReport u F).work + 6 ≤ 9*(1+c.length+LocalCNF.records F)+1
    omega

private def appendReport (n : CNF.Clause α) : CNF.Clause α → Meter (CNF.Clause α)
  | [] => ⟨n,1⟩
  | l::p => let t := appendReport n p
            ⟨l::t.value,t.work+1⟩

omit [DecidableEq α] in
private theorem append_spec (p n : CNF.Clause α) :
    (appendReport n p).value = p++n ∧ (appendReport n p).work=p.length+1 := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons l p ih => simp [appendReport,ih.1,ih.2]

private def joinReport (cs : CNF α) : CNF α → CNF α → Meter (Option (CNF α))
  | [],_ | _,[] => ⟨some cs,4⟩
  | [p],[n] =>
    let t := appendReport n p
    ⟨some (t.value::cs),t.work+5⟩
  | _,_ => ⟨none,5⟩

omit [DecidableEq α] in
private theorem join_spec (cs ps ns : CNF α) :
    (joinReport cs ps ns).value=resolve cs ps ns ∧ (joinReport cs ps ns).work≤LocalCNF.records ps+6 := by
  cases ps with
  | nil => simp [joinReport,resolve,LocalCNF.records]
  | cons p ps =>
    cases ns with
    | nil => simp [joinReport,resolve]
    | cons n ns =>
      cases ps <;> cases ns <;> simp [joinReport,resolve,LocalCNF.records,(append_spec p n).1,(append_spec p n).2]

def stepReport (F : CNF α) (u : α) : Meter (Option (Move α)) :=
  let s := partReport u F
  let r := joinReport s.value.kept s.value.positive s.value.negative
  ⟨r.value.map (fun out => ⟨out,s.value.positive⟩),s.work+r.work+4⟩

theorem step_value (F : CNF α) (u : α) : (stepReport F u).value=step F u := by
  simp only [stepReport,step,part_value,(join_spec ..).1]

theorem positive_records (F : CNF α) (u : α) : LocalCNF.records (bins u F).positive≤LocalCNF.records F := by
  have h := bins_cost F u 1 (fun _ => 1)
  have smaller := charge_mono 1 (without u (fun _ => 1)) (fun _ => 1)
    (fun l => by unfold without; split <;> omega) F
  simp only [records_eq] at h smaller
  omega

theorem step_work (F : CNF α) (u : α) : (stepReport F u).work≤10*LocalCNF.records F+11 := by
  unfold stepReport
  simp only [part_value]
  have h := (join_spec (bins u F).kept (bins u F).positive (bins u F).negative).2
  have pos := positive_records F u
  have scan := part_work u F
  omega

def sweepReport : List α → CNF α → Meter (Pass α)
  | [],F => ⟨⟨F,[]⟩,1⟩
  | u::us,F =>
    let m := stepReport F u
    match m.value with
    | none => let q := sweepReport us F
              ⟨q.value,m.work+q.work+4⟩
    | some s => let q := sweepReport us s.residual
                ⟨⟨q.value.residual,(u,s.positive)::q.value.frames⟩,m.work+q.work+4⟩

theorem sweep_value (us : List α) (F : CNF α) : (sweepReport us F).value = sweep us F := by
  induction us generalizing F with
  | nil => rfl
  | cons u us ih => cases hit : step F u <;> simp [sweepReport,step_value,sweep,hit,ih]

theorem sweep_work (us : List α) (F : CNF α) :
    (sweepReport us F).work≤us.length*(10*LocalCNF.records F+15)+1 := by
  induction us generalizing F with
  | nil => simp [sweepReport]
  | cons u us ih =>
    have pivot := step_work F u
    cases hit : step F u with
    | none =>
      simp only [sweepReport,step_value,hit,List.length_cons,Nat.add_mul,one_mul]
      have tail := ih F
      omega
    | some m =>
      simp only [sweepReport,step_value,hit,List.length_cons,Nat.add_mul,one_mul]
      have count := records_le hit
      have cap := Nat.mul_le_mul_left us.length (by omega :
        10 * LocalCNF.records m.residual + 15 ≤ 10 * LocalCNF.records F + 15)
      have tail := ih m.residual
      omega

theorem prepare_work (F : CNF (Fin n)) :
    (sweepReport (List.finRange n) F).work ≤ n*(10*LocalCNF.records F+15)+1 := by
  simpa using sweep_work (List.finRange n) F

end PhysicalPnp.ClauseSparseEliminate
