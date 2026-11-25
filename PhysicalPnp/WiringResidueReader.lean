import PhysicalPnp.WiringResidueConnected
import PhysicalPnp.FiniteObservation

/-! On these canonically numbered promise files the eighth binary symbol
separates the two wirings. A finite one-pass tape scanner needs no counts. -/
namespace PhysicalPnp.WiringResidue

def header (b : Bool) : Word := [true,true,true,false,true,true,true,!b]

open Std.Sat
open private frame emitFormula emitLiteral from PhysicalPnp.HistoryCNF

private theorem leading {v : ℕ} (t : SharingCircle.Triple (Fin k×Fin v))
    (rest : Wiring (Fin k×Fin v)) (b : Bool) (first : (finProdFinEquiv t.a).val=0)
    (second : (finProdFinEquiv t.b).val=if b then 2 else 1) :
    (emit (t::rest)).take 8=header b := by
  simp only [emit,numbered,formula,List.flatMap_cons,SharingCircle.Triple.rows,CNF.relabel,
    CNF.Clause.relabel,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    HistoryCNF.serialize,emitFormula,frame,emitLiteral,first,second]
  have one_ : Nat.bits 1=[true] := by simpa only [Nat.mul_zero,Nat.zero_add,Nat.zero_bits] using Nat.bit1_bits 0
  have two_ : Nat.bits 2=[false,true] := by simpa only [Nat.mul_one,one_] using Nat.bit0_bits 1 (by decide)
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.zero_bits,one_,two_,frame,
    List.cons_append,List.nil_append] <;> rfl

/-- The second literal of the leading positive triple has address 2 or 1.
Their least significant address digits already differ. -/
theorem copied_header (k : ℕ) (b : Bool) : (word (k+1) b).take 8=header b := by
  cases b <;> simp only [word,copies,List.finRange_succ,List.flatMap_cons,base,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append] <;>
    apply leading <;> simp [move,finProdFinEquiv]

theorem joined_header (k : ℕ) (b : Bool) : (Connected.word (k+1) b).take 8=header b := by
  cases b <;> simp only [Connected.word,Connected.wiring,List.finRange_succ,List.flatMap_cons,
    Connected.stage,Connected.core,base,List.map_cons,List.map_nil,List.cons_append,List.nil_append] <;>
    apply leading <;> simp [move,finProdFinEquiv,Connected.old]

inductive State
  | skip (remaining : Fin 8)
  | done (answer : Bool)
  deriving Fintype

def step : State→Bool→State
  | .done a,_=>.done a
  | .skip n,b=>if n.val=0 then .done (!b) else .skip ⟨n.val-1,by omega⟩

def finish : State→Bool
  | .skip _=>true
  | .done a=>a

def structural (w : Word) := finish (w.foldl step (.skip 7))

private theorem stable (a : Bool) (w : Word) : w.foldl step (.done a)=.done a := by
  induction w with
  | nil=>rfl
  | cons bit rest ih=>exact ih

theorem reads_header (w : Word) (b : Bool) (h : w.take 8=header b) : structural w=b := by
  have first : (header b).foldl step (.skip 7)=.done b:=by cases b <;> rfl
  unfold structural
  rw [←List.take_append_drop 8 w,List.foldl_append,h,first,stable]
  rfl

theorem copied_read (k : ℕ) (b : Bool) : structural (word k b)=true ↔ HistoryCNF.BinarySAT (word k b) := by
  cases k with
  | zero=>rw [word_iff];simp [show structural (word 0 b)=true from rfl]
  | succ k=>rw [reads_header _ b (copied_header k b),word_iff];simp

theorem joined_read (k : ℕ) (b : Bool) :
    structural (Connected.word k b)=true ↔ HistoryCNF.BinarySAT (Connected.word k b) := by
  cases k with
  | zero=>rw [Connected.verdict];simp [show structural (Connected.word 0 b)=true from rfl]
  | succ k=>rw [reads_header _ b (joined_header k b),Connected.verdict];simp

theorem native : ∃ M : Machine,∀w : Word,
    (M.run (M.initial w []) (w.length+1)).control=.halt (structural w) :=
  FiniteObservation.linear_scanner (State.skip 7) step finish

def numberedReadout (W : Wiring (Fin k×Fin d)) (P : Probe k d) : Scalar :=
  ∑ a : {a : Fin (k*d)→Bool // (numbered W).eval a=true},
    P.weight (fun i j=>a.val (finProdFinEquiv (i.val,j)))

theorem numbered_readout (W : Wiring (Fin k×Fin d)) (P : Probe k d) :
    numberedReadout W P=readout W P :=
  (numberEquiv W).sum_comp (fun x=>P.weight (fun i j=>x.val (i.val,j)))

theorem numbered_run (D : Experiment k 13 R) :
    D.run (numberedReadout (Connected.wiring k true))=
      D.run (numberedReadout (Connected.wiring k false)) := by
  apply same_run
  intro p h
  rw [numbered_readout,numbered_readout,Connected.readout_zero _ true _ h,Connected.readout_zero _ false _ h]

end PhysicalPnp.WiringResidue
