import PhysicalPnp.FixedSearchParityReaderRaw
import PhysicalPnp.FixedSearchParityWitness

/-! A single native program answers every false-pin question along the
unique satisfying path, for every chain length. Starting at the queried
name, the XOR of the remaining signed edges gives the complement of
its value, since the last site is pinned true. -/
namespace PhysicalPnp.FixedSearch.ParityReader

open QuantumRawParity (Bits edges instantiate)
open Std.Sat (CNF)

private theorem append_rows [DecidableEq A] (i : A) (F G : List (List (A×Bool))) (a : Acc) :
    summarize i (F++G) a=summarize i G (summarize i F a) := List.foldl_append

private def advance (x : Bits n) (key : Fin (n+1)) (a : Acc) (j : Fin n) : Acc :=
  let active := a.active || decide (j.castSucc=key)
  ⟨active,a.parity ^^ (active && x j)⟩

private theorem edge (x : Bits n) (key : Fin (n+1)) (j : Fin n) (a : Acc) :
    summarize key (instantiate x (edges j)) a=advance x key a j := by
  simp [summarize,row,token,acceptLiteral,instantiate,edges,QuantumRawParity.Source.read,advance]

private theorem edges_fold (x : Bits n) (key : Fin (n+1)) (js : List (Fin n)) (a : Acc) :
    summarize key (instantiate x (js.flatMap edges)) a=js.foldl (advance x key) a := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    change summarize key (instantiate x (edges j) ++ instantiate x (js.flatMap edges)) a=_
    rw [append_rows,edge,ih,List.foldl_cons]

private theorem fold_path {A : Type} (states : Fin (n+1)→A) (step : A→Fin n→A)
    (move : ∀j,step (states j.castSucc) j=states j.succ) :
    (List.finRange n).foldl step (states 0)=states (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,
      show step (states 0) 0=states (Fin.succ 0) from move 0]
    exact ih (Fin.tail states) (fun a j=>step a j.succ) (fun j=>move j.succ)

private def crossed (x : Bits n) (k j : Fin (n+1)) : Acc :=
  if k.val<j.val then ⟨true,ParityWitness.witness x k ^^ ParityWitness.witness x j⟩ else ⟨false,false⟩

private theorem crossing (x : Bits n) (k : Fin (n+1)) (j : Fin n) :
    advance x k (crossed x k j.castSucc) j=crossed x k j.succ := by
  have step : ParityWitness.witness x j.succ=(ParityWitness.witness x j.castSucc ^^ x j) := by
    simpa only [ParityWitness.witness,ClauseOverlapLadder.next,Bool.xor_false] using
      ClauseOverlapLadder.path_step (!ClauseOverlapLadder.total x) (fun _=>false) x j
  rcases lt_trichotomy k.val j.val with earlier | here | later
  · have ne : j.castSucc≠k := fun e=>earlier.ne (congrArg Fin.val e.symm)
    simp [advance,crossed,Fin.val_succ,earlier,show k.val<j.val+1 by omega,ne,step,Bool.xor_assoc]
  · have eq : k=j.castSucc := Fin.ext here
    subst k
    simp [advance,crossed,Fin.val_succ,step,←Bool.xor_assoc]
  · have ne : j.castSucc≠k := fun e=>later.ne (congrArg Fin.val e)
    simp [advance,crossed,Fin.val_succ,show ¬k.val<j.val by omega,show ¬k.val<j.val+1 by omega,ne]

theorem core_summary (x : Bits n) (i : Fin (n+1)) :
    (summarize i (ParityWitness.core x) ⟨false,false⟩).parity= !(ParityWitness.witness x i) := by
  have start : crossed x i 0=⟨false,false⟩ := by simp [crossed]
  have path := fold_path (crossed x i) (advance x i) (crossing x i)
  rw [start] at path
  have ends : ParityWitness.witness x (Fin.last n)=true := by
    rw [ParityWitness.witness,ClauseOverlapLadder.path_last,ClauseOverlapLadder.total_false]
    cases ClauseOverlapLadder.total x <;> rfl
  rw [ParityWitness.core,append_rows,edges_fold,path]
  change (crossed x i (Fin.last n)).parity=_
  by_cases h : i.val<n
  · simp [crossed,h,ends]
  · have eq : i=Fin.last n := Fin.ext (by have hi:=i.isLt; change i.val=n; omega)
    simp [eq,crossed,ends]

private theorem skip_units [DecidableEq A] (key : A) (F : List (List (A×Bool)))
    (units : ∀c∈F,c.length=1) (a : Acc) : summarize key F a=a := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (units c (by simp))
    change summarize key cs a=a
    exact ih (fun d hd=>units d (List.mem_cons_of_mem _ hd))

theorem predicts_units (x : Bits n) (i : Fin (n+1)) (F : CNF (Fin (n+1)))
    (units : ∀c∈F,c.length=1) :
    let z := HistoryCNF.serialize (pin (F++ParityWitness.core x) i false)
    (machine.run (machine.initial z []) (clock.eval z.length)).control=.halt (!(ParityWitness.witness x i)) := by
  simpa only [pin,append_rows,skip_units i F units,core_summary] using typed_predicts i (F++ParityWitness.core x)

theorem predicts (x : Bits n) (i : Fin (n+1)) (prior : List (Fin (n+1)×Bool)) :
    let z := HistoryCNF.serialize (pin ((prior.map (fun l=>[l]))++ParityWitness.core x) i false)
    (machine.run (machine.initial z []) (clock.eval z.length)).control=.halt (!(ParityWitness.witness x i)) := by
  apply predicts_units
  intro c hc
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
  rfl

end PhysicalPnp.FixedSearch.ParityReader
