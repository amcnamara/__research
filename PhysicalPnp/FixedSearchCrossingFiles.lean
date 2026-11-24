import PhysicalPnp.FixedSearchLastRaw
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-! Two opposite unit clauses with independently chosen binary names.
Common high one digits create a genuine gap with canonical binary names.
The existing quadratic-clock last-name machine decides SAT on this family. -/
namespace PhysicalPnp.FixedSearch.Crossing.Files

open BinarySATRaw
open private frame emitFormula emitLiteral from PhysicalPnp.HistoryCNF

abbrev Payload (n : ℕ) := Fin n → Bool

def name (a : Payload n) := List.ofFn a ++ List.replicate n true

def value (a : Payload n) := (name a).foldr Nat.bit 0

def formula (a b : Payload n) : BinarySATRaw.Formula := [[(name a,false)],[(name b,true)]]

def file (a b : Payload n) : Word := code (formula a b)

private theorem numeral (a b : Word) (len : a.length=b.length)
    (eq : a.foldr Nat.bit 0=b.foldr Nat.bit 0) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons i as ih =>
    cases b with
    | nil => simp at len
    | cons j bs =>
      have rem : as.length=bs.length := by simpa using len
      cases i <;> cases j <;> simp only [List.foldr_cons,Nat.bit_false,Nat.bit_true] at eq <;>
        first | (exact congrArg (List.cons _) (ih bs rem (by omega))) | omega

theorem name_injective (n : ℕ) : Function.Injective (@name n) := by
  intro a b same
  exact List.ofFn_injective (List.append_cancel_right same)

theorem value_injective (n : ℕ) : Function.Injective (@value n) := by
  intro a b same
  exact name_injective n (numeral _ _ (by simp [name]) same)

private theorem high_one (w : Word) : let ds := w++[true]
    ds.foldr Nat.bit 0≠0 ∧ (ds.foldr Nat.bit 0).bits=ds := by
  induction w with
  | nil => simp [Nat.bit_true]
  | cons b w ih =>
    let v := (w++[true]).foldr Nat.bit 0
    change Nat.bit b v≠0 ∧ (Nat.bit b v).bits=b::(w++[true])
    exact ⟨Nat.bit_ne_zero b ih.1,(Nat.bits_append_bit v b (fun h => (ih.1 h).elim)).trans (congrArg (List.cons b) ih.2)⟩

theorem canonical (a : Payload n) : (value a).bits=name a := by
  cases n with
  | zero => simp [name,value,List.ofFn_zero]
  | succ n =>
    have spell : name a=(List.ofFn a++List.replicate n true)++[true] := by
      simp [name,List.replicate_succ',List.append_assoc]
    rw [value,spell]
    exact (high_one _).2

theorem value_bound (a : Payload n) : value a<2^(2*n) := by
  simpa [←Nat.size_eq_bits_len,canonical,name,Nat.two_mul] using Nat.lt_size_self (value a)

def typed (a b : Payload n) : Std.Sat.CNF (Fin (2^(2*n))) :=
  [[(⟨value a,value_bound a⟩,false)],[(⟨value b,value_bound b⟩,true)]]

theorem serialized (a b : Payload n) : HistoryCNF.serialize (typed a b)=file a b := by
  simp [typed,HistoryCNF.serialize,emitFormula,emitLiteral,Std.Sat.CNF.relabel,Std.Sat.CNF.Clause.relabel,
    file,formula,code,clauseCode,literalCode,digitsCode,frame,canonical]

private theorem eval (a b : Payload n) (x : ℕ → Bool) :
    (meaning (formula a b)).eval x = ((!x (value a)) && x (value b)) := by
  change (((x (value a)==false) || false) && (((x (value b)==true) || false) && true))=_
  cases x (value a) <;> cases x (value b) <;> rfl

theorem sat (a b : Payload n) : HistoryCNF.binarySATLanguage (file a b)=decide (a≠b) := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,decide_eq_true_eq]
  have parsed := parse_code (formula a b)
  change HistoryCNF.BinarySAT (code (formula a b)) ↔ a≠b
  constructor
  · rintro ⟨F,hp,x,yes⟩ rfl
    rw [parsed] at hp
    cases hp
    rw [eval] at yes
    cases hx : x (value a) <;> simp [hx] at yes
  · intro ne
    refine ⟨_,parsed,(fun i => decide (i=value b)),?_⟩
    simp [eval,show value a≠value b from fun e => ne (value_injective n e)]

/-- One total language in ordinary P agreeing with SAT on all these files. -/
noncomputable def easy (x : Word) : Bool :=
  decide ((Last.machine.run (Last.machine.initial x []) (Last.clock.eval x.length)).control=.halt true)

theorem easy_inP : InP easy := by
  refine ⟨Last.machine,Last.clock,fun x => ?_⟩
  obtain ⟨b,h⟩ := Last.halts_all x
  cases b <;> simp [easy,h]

theorem easy_file (a b : Payload n) : easy (file a b)=decide (a≠b) := by
  have pred := Last.raw_predicts (name a) [[(name b,true)]]
  change (Last.machine.run (Last.machine.initial (file a b) []) (Last.clock.eval (file a b).length)).control=_ at pred
  by_cases eq : a=b
  · subst b; simp [easy,pred,Last.rawLast,Last.lastClause]
  · have dis : name b≠name a := fun h => eq (name_injective _ h.symm)
    simp [easy,pred,Last.rawLast,Last.lastClause,dis,eq]

def lanes (w : Word) := w.flatMap (fun b => [true,b])

private theorem digit_shape (w : Word) : digitsCode w=lanes w ++ [false] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun z => true::a::z) ih

def left (a : Payload n) := [true,true,false]++lanes (List.ofFn a)
def gap (n : ℕ) := lanes (List.replicate n true)++[false,false,true,true,true]
def right (b : Payload n) := lanes (name b)++[false,false,false]

theorem shape (a b : Payload n) : file a b=left a++gap n++right b := by
  simp [file,formula,code,clauseCode,literalCode,frame,digit_shape,left,gap,right,name,lanes,List.flatMap_append,
    List.append_assoc]

private theorem lanes_length (w : Word) : (lanes w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => change (lanes w).length+1+1=2*(w.length+1); omega

theorem lengths (a b : Payload n) : (left a).length=2*n+3 ∧ (gap n).length=2*n+5 ∧ (right b).length=4*n+3 := by
  simp [left,gap,right,name,lanes_length]; omega

theorem file_length (a b : Payload n) : (file a b).length=8*n+11 := by
  obtain ⟨l,g,r⟩ := lengths a b
  simp only [shape,List.length_append,l,g,r]; omega

theorem quadratic_upper (a b : Payload n) :
    (Last.machine.run (Last.machine.initial (file a b) []) (4*(8*n+13)^2)).control=
      .halt (HistoryCNF.binarySATLanguage (file a b)) := by
  obtain ⟨ans,halt⟩ := Last.halts_all (file a b)
  have answer : easy (file a b)=ans := by cases ans <;> simp [easy,halt]
  rw [←answer,easy_file] at halt
  rw [Last.clock_eval,file_length,show 8*n+11+2=8*n+13 by omega] at halt
  simpa only [sat] using halt

/-- The chosen boundaries are strictly to the right of the starting head. -/
def cuts (n : ℕ) : Finset ℤ := Finset.Ico (2*(n:ℤ)+3) (3*(n:ℤ)+3)

theorem cut_count (n : ℕ) : (cuts n).card=n := by simp [cuts,Int.card_Ico]; omega

private theorem early (p a b : Word) {i : ℤ} (hi : i<p.length) : layout (p++a) [] i=layout (p++b) [] i := by
  by_cases neg : i<0
  · simp [layout,neg]
  · have valid : i.toNat<(p.map Mark.bit).length := by simp; omega
    simp only [layout,neg,if_false,List.map_append,List.append_assoc,List.map_nil,List.append_nil,
      List.getElem?_append_left valid]

private theorem late (a b post : Word) (len : a.length=b.length) {i : ℤ} (hi : (a.length:ℤ)≤i) :
    layout (a++post) [] i=layout (b++post) [] i := by
  have positive : ¬i<0 := by omega
  have va : (a.map Mark.bit).length≤i.toNat := by simp; omega
  have vb : (b.map Mark.bit).length≤i.toNat := by simp; omega
  simp only [layout,positive,if_false,List.map_append,List.append_assoc,List.map_nil,List.append_nil,
    List.getElem?_append_right va,List.getElem?_append_right vb,List.length_map,len]

theorem before (a b : Payload n) (k : ℤ) (hk : k∈cuts n) (i : ℤ) (hi : i<k) :
    layout (file a b) [] i=layout (file a a) [] i := by
  have range := Finset.mem_Ico.mp hk
  have h := lengths a b
  rw [shape,shape]
  apply early
  simp only [List.length_append,h.1,h.2.1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
  omega

theorem after (a b : Payload n) (k : ℤ) (hk : k∈cuts n) (i : ℤ) (hi : k≤i) :
    layout (file a b) [] i=layout (file b b) [] i := by
  have range := Finset.mem_Ico.mp hk
  obtain ⟨la,_,_⟩ := lengths a b
  obtain ⟨lb,_,_⟩ := lengths b b
  rw [shape,shape,List.append_assoc,List.append_assoc]
  apply late _ _ _ (la.trans lb.symm)
  rw [la]; omega

end PhysicalPnp.FixedSearch.Crossing.Files
