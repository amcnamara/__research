import PhysicalPnp.IncidenceBagColorFileRead
import PhysicalPnp.FiniteObservation
import PhysicalPnp.VerifierMaskHornRecoveryParityNative
import Mathlib.Data.List.OfFn

/-! A single native input pass on the actual twin-cycle formula. The only
per-clause statistic is whether a third literal occurred. The two-color
construction has one long row for each undemanded twin and only short rows
after the even-length vertex block. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead.Native

open BinarySATRaw (digitsCode clauseCode code)
open VerifierMaskSlots (Phase next)
open private phaseIds from PhysicalPnp.VerifierMaskHornRecoveryParityNative
open private scanMachine scan_prefix scan_result from PhysicalPnp.FiniteObservation
open private twinIndex from PhysicalPnp.IncidenceBagColorFileRead

/-- Pending values 0, 1, 2 mean no row, a short row, and a long row. -/
private abbrev Acc:=Bool×Fin 3
private def push (q : Acc) (long : Bool) : Acc :=
  if q.2=0 then (q.1,if long then 2 else 1)
  else (q.1 || (decide (q.2=2) && long),0)

private theorem pair (seen a b : Bool) :
    push (push (seen,0) a) b=(seen || (a && b),0) := by cases a <;> cases b <;> cases seen <;> decide

private theorem short_tail (n : ℕ) (q : Acc) :
    ((List.replicate n false).foldl push q).1=q.1 := by
  induction n generalizing q with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ,List.foldl_cons,ih]
    rcases q with ⟨a,b⟩; fin_cases b <;> simp [push]

private def unpair (ps : List (Bool×Bool)) : Word := (ps.map (fun p=>[p.1,p.2])).flatten
private def missing (p : Bool×Bool) := !(p.1 || p.2)
private def groups (f : Bits (n*2)) := List.ofFn (fun i=>(f (Twins.site i false),f (Twins.site i true)))

private theorem unpair_groups (f : Bits (n*2)) : List.ofFn f=unpair (groups f) := by
  unfold unpair groups
  rw [List.ofFn_mul,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [List.ofFn_succ,List.ofFn_zero,Function.comp_apply]
  apply congrArg₂ (fun a b=>[a,b]) <;> apply congrArg f <;> apply Fin.ext <;> simp [twinIndex,Nat.mul_comm]

private theorem reversed (ps : List (Bool×Bool)) (seen : Bool) :
    (((unpair ps).reverse.map (!·)).foldl push (seen,0))=(seen || ps.any missing,0) := by
  induction ps with
  | nil=>simp [unpair]
  | cons p ps ih=>
    change (([p.1,p.2]++unpair ps).reverse.map (!·)).foldl push (seen,0)=_
    rw [List.reverse_append,List.map_append,List.foldl_append,ih]
    change push (push (seen || ps.any missing,0) (!p.2)) (!p.1)=_
    rw [pair]
    simp [missing,Bool.and_comm,Bool.or_comm,Bool.or_left_comm,Bool.or_assoc]

private theorem groups_scan (f : Bits (n*2)) : (groups f).any missing=Twins.scan f := by
  apply Bool.eq_iff_iff.mpr
  simp [groups,Twins.scan,missing,List.any_eq_true]

private def long (row : List Bool) := decide (2<row.length)

private theorem file_lengths (es : Edges n) (f : Bits n) :
    (signedRows ((Formula.compile (completed es 2 f)).relabel Fin.val)).map long=
      ((List.ofFn f).reverse.map (!·)) ++ List.replicate (2*es.length) false := by
  rw [signs_relabel,completed,two_shapes,List.map_append,List.map_replicate,List.map_reverse,List.map_ofFn,
    List.map_reverse,List.map_ofFn]
  have tag (b : Bool) : long (if b then [true,true] else [true,true,false,true])= !b := by cases b <;> decide
  congr 2
  exact congrArg List.ofFn (funext (fun j=>tag (f j)))

private abbrev Reg := Phase × Fin 4 × Acc
private def bump (k : Fin 4) : Fin 4 := ⟨min 3 (k.val+1),by omega⟩

private def step (s : Reg) (b : Bool) : Reg :=
  (next s.1 b,if s.1=.clause then
    if b then (bump s.2.1,s.2.2) else (0,push s.2.2 (decide (2<s.2.1.val)))
    else s.2)

private theorem digits (ds : Word) (u : Fin 4) (q : Acc) :
    (digitsCode ds).foldl step (.tag,u,q)=(.clause,u,q) := by
  induction ds with | nil=>rfl | cons b ds ih=>exact ih

private theorem clause (c : List BinarySATRaw.Literal) (u : Fin 4) (q : Acc) :
    (clauseCode c).foldl step (.clause,u,q)=(.top,0,push q (decide (2<u.val+c.length))) := by
  induction c generalizing u with
  | nil=>rfl
  | cons l c ih=>
    change ((l.2::digitsCode l.1)++clauseCode c).foldl step (.sign,bump u,q)=_
    rw [List.foldl_append]
    change (clauseCode c).foldl step ((digitsCode l.1).foldl step (.tag,bump u,q))=_
    rw [digits,ih]
    have e : (2<(bump u).val+c.length) ↔ (2<u.val+(l::c).length) := by simp only [bump,List.length_cons]; omega
    simp only [e]

private theorem formula (R : BinarySATRaw.Formula) (q : Acc) :
    (code R).foldl step (.top,0,q)=(.stop,0,(R.map (fun c=>decide (2<c.length))).foldl push q) := by
  induction R generalizing q with
  | nil=>rfl
  | cons c R ih=>
    change (clauseCode c++code R).foldl step (.clause,0,q)=_
    rw [List.foldl_append,clause,ih]
    simp

def raw (x : Word) : Bool := (x.foldl step (.top,0,false,0)).2.2.1

theorem parsed (x : Word) (F : Std.Sat.CNF ℕ) (ok : HistoryCNF.parse x=some F) :
    raw x=(((signedRows F).map long).foldl push (false,0)).1 := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp ok
  simp [raw,formula,signedRows,signs,long,BinarySATRaw.meaning,List.map_map,Function.comp_def]

theorem file_data (es : Edges (n*2)) (f : Bits (n*2)) : raw (file es 2 f)=Twins.scan f := by
  have p : HistoryCNF.parse (file es 2 f)=some ((Formula.compile (completed es 2 f)).relabel Fin.val) :=
    Examples.parsed_word _
  rw [parsed _ _ p,file_lengths,List.foldl_append,short_tail,unpair_groups,reversed,groups_scan]
  rfl

private def accIndex : Acc ≃ Fin 6 := (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv
private def memoIndex : (Fin 4 × Acc) ≃ Fin 24 := ((Equiv.refl _).prodCongr accIndex).trans finProdFinEquiv
private def index : Reg ≃ Fin 144 := (phaseIds.prodCongr memoIndex).trans finProdFinEquiv
private def advance (i : Fin 144) (b : Bool) := index (step (index.symm i) b)
private def finish (i : Fin 144) : Bool := (index.symm i).2.2.1

def machine := scanMachine (q:=143) advance finish

theorem finite_control : machine.extraStates+1=144 ∧ machine.workSymbols=0 := ⟨rfl,rfl⟩

private theorem simulate (x : Word) (i : Fin 144) : index.symm (x.foldl advance i)=x.foldl step (index.symm i) := by
  induction x generalizing i with
  | nil=>rfl
  | cons b x ih=>simp [List.foldl,advance,ih]

theorem halts (x : Word) : (machine.run (machine.initial x []) (x.length+1)).control=.halt (raw x) := by
  have h:=congrArg (fun q : Reg=>q.2.2.1) (simulate x 0)
  exact (scan_result (q:=143) advance finish x).trans (congrArg Control.halt h)

theorem streaming (x : Word) (t : ℕ) (early : t≤x.length) :
    let z:=machine.run (machine.initial x []) t
    (∃q,z.control=.live q) ∧ z.pos=t ∧ z.tape=(machine.initial x []).tape := by
  have h:=scan_prefix (q:=143) advance finish x t early
  change machine.run (machine.initial x []) t=_ at h
  dsimp only; rw [h]; exact ⟨⟨_,rfl⟩,rfl,rfl⟩

/-- One fixed read-only machine, no chart, graph-size register, private
mask, or random access. The final delimiter costs one ordinary transition. -/
theorem native_file (k : ℕ) (f : Bits (Cycle.size k*2)) :
    let x:=file (Twins.graph k) 2 f
    (machine.run (machine.initial x []) (x.length+1)).control=.halt (HistoryCNF.binarySATLanguage x) := by
  dsimp only
  rw [halts,file_data]
  apply congrArg Control.halt
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct]
  exact (Twins.file_scan k f).symm

end PhysicalPnp.IncidenceBag.Color.FileRead.Native
