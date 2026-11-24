import PhysicalPnp.HistoryWriterStream
import PhysicalPnp.BinarySATLiteralWriter

/-! Tape representation for streaming cursor programs. The squares strictly
before each cursor carry its unary flag. Looking for the first clear square
finds that cursor, including a cursor beyond the raw input delimiter. -/

namespace PhysicalPnp.HistoryWriter.Stream.Tape

open ConeLoader
open private prefixTape extend from PhysicalPnp.BinarySATLiteralWriter

@[ext] structure Cell (R : Type) where
  origin : Bool
  raw : Mark
  flag : R→Bool
  out : Mark

instance [Fintype R] [DecidableEq R] : Fintype (Cell R) :=
  Fintype.ofEquiv (Bool × Mark × (R→Bool) × Mark)
    ⟨fun c=>⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩,fun c=>(c.origin,c.raw,c.flag,c.out),
      fun _=>rfl,fun _=>rfl⟩

inductive Mode (Q R : Type)
  | boot | seek (pc : Option Q) | home (cont : Option (Option Q)) | erase (r : R) (pc : Option Q)
  deriving Fintype

def busy (c : Cell R) : Option R → Bool
  | none => decide (c.out ≠ .blank)
  | some r => c.flag r

def target (G : Graph R Q) : Option Q→Option R
  | none=>none
  | some q=>match G q with | .point r _=>some r | .emit _ _=>none

def mark [DecidableEq R] (c : Cell R) (r : R) (on : Bool) := {c with flag:=Function.update c.flag r on}

def resume : Option (Option Q) → Mode Q R ⊕ Bool
  | none=>.inr true | some p=>.inl (.seek p)

def found [DecidableEq R] (G : Graph R Q) (pc : Option Q) (c : Cell R) : Instr (Mode Q R) (Cell R) :=
  match pc with
  | none => ⟨.stay,.inl (.home none),{c with out:=.delimiter}⟩
  | some q => match G q with
    | .emit bit next => ⟨.stay,.inl (.home (some next)),{c with out:=.bit bit}⟩
    | .point r f => match f ⟨c.raw,busy c⟩ with
      | .stay next => ⟨.stay,.inl (.home (some next)),c⟩
      | .bump next => ⟨.stay,.inl (.home (some next)),mark c r true⟩
      | .reset next => ⟨.stay,.inl (.erase r next),c⟩

def table [DecidableEq R] (G : Graph R Q) (start : Option Q) : Table (Mode Q R) (Cell R) where
  start := .boot
  input m := ⟨false,m,fun _=>false,.blank⟩
  act
    | .boot,c => ⟨.stay,.inl (.seek start),{c with origin:=true}⟩
    | .seek pc,c => if busy c (target G pc) then ⟨.right,.inl (.seek pc),c⟩ else found G pc c
    | .home cont,c => if c.origin then ⟨.stay,resume cont,c⟩ else ⟨.left,.inl (.home cont),c⟩
    | .erase r pc,c => if c.origin then ⟨.stay,.inl (.seek pc),mark c r false⟩
      else ⟨.left,.inl (.erase r pc),mark c r false⟩

def span (i : ℤ) (v : ℕ) := decide (0≤i ∧ i<(v:ℤ))

def memory (x : Word) (b : Bank R) (j : ℤ) : Cell R :=
  ⟨decide (j=0),layout x [] j,fun r=>span j (b.reg r),prefixTape (b.out.map Mark.bit) j⟩

theorem busy_memory (x : Word) (b : Bank R) (i : ℕ) (j : Option R) :
    busy (memory x b i) j=decide (i<at_ b j) := by
  cases j with
  | some r => simp [busy,memory,span,at_]
  | none =>
    by_cases h : i<b.out.length
    · have pos : ¬(i:ℤ)<0 := by omega
      simp [busy,memory,prefixTape,pos,at_,List.getElem?_eq_getElem h,h]
    · have past : b.out.length≤i := by omega
      have pos : ¬(i:ℤ)<0 := by omega
      simp [busy,memory,prefixTape,pos,at_,List.getElem?_eq_none past,h]

theorem read_view (x : Word) (b : Bank R) (r : R) :
    (⟨(memory x b (b.reg r)).raw,busy (memory x b (b.reg r))⟩ : View R)=view x b r := by
  congr 1; funext j; exact busy_memory x b _ j

private theorem change_marker [DecidableEq R] (x : Word) (b : Bank R) (r : R) (i v : ℕ) (on_ : Bool)
    (here : span i v=on_) (away : ∀j : ℤ, j≠(i:ℤ) → span j (b.reg r)=span j v) :
    Function.update (memory x b) (i:ℤ) (mark (memory x b i) r on_) = memory x (set b r v) := by
  funext j
  by_cases h : j=(i:ℤ)
  · subst j
    simp only [Function.update_self,memory,mark,set]
    congr 1; funext s
    by_cases e : s=r <;> simp [Function.update_apply,e,here]
  · rw [Function.update_of_ne h]
    simp only [memory,set]
    congr 1; funext s
    by_cases e : s=r <;> simp [Function.update_apply,e,away j h]

theorem bump_marker [DecidableEq R] (x : Word) (b : Bank R) (r : R) :
    Function.update (memory x b) (b.reg r:ℤ) (mark (memory x b (b.reg r)) r true) =
      memory x (set b r (b.reg r+1)) := by
  apply change_marker
  · simp [span]
  · intro j h
    unfold span
    congr 1
    apply propext; omega

theorem erase_marker [DecidableEq R] (x : Word) (b : Bank R) (r : R) (i : ℕ)
    (lo : i≤b.reg r) (hi : b.reg r≤i+1) :
    Function.update (memory x b) (i:ℤ) (mark (memory x b i) r false) = memory x (set b r i) := by
  apply change_marker
  · simp [span]
  · intro j h
    unfold span
    congr 1
    apply propext; omega

theorem append_bit (x : Word) (b : Bank R) (bit : Bool) :
    Function.update (memory x b) (b.out.length:ℤ) {(memory x b b.out.length) with out:=.bit bit} =
      memory x (push b bit) := by
  have h := extend (b.out.map Mark.bit) (.bit bit)
  simp only [List.length_map] at h
  funext j
  by_cases at_ : j=(b.out.length:ℤ) <;>
    simp [memory,push,Function.update_apply,at_,h]

def live (a : ℤ→Cell R) (i : ℤ) (q : Mode Q R) : Frame (Mode Q R) (Cell R) := ⟨i,.inl q,a⟩

theorem boot [DecidableEq R] (G : Graph R Q) (start : Option Q) (x : Word) :
    (table G start).step ((table G start).initial x) = live (memory x (zero R)) 0 (.seek start) := by
  simp only [Table.step,Table.initial,table,live,Direction.offset,add_zero]
  congr 1
  funext j
  have no (i : ℤ) : span i 0=false := by unfold span; simp only [Int.natCast_zero,decide_eq_false_iff_not]; omega
  by_cases h : j=0 <;>
    simp [memory,zero,no,prefixTape,Function.update_apply,Function.comp_def,h]

private theorem walk (P : Table (Mode Q R) (Cell R)) (a : ℤ→Cell R) (p : ℤ) (q : Mode Q R)
    (dir : Direction) (k : ℕ)
    (acts : ∀j : ℕ,j<k → let v:=p+(j:ℤ)*dir.offset
      P.act q (a v)=⟨dir,.inl q,a v⟩) : P.run (live a p q) k=live a (p+(k:ℤ)*dir.offset) q := by
  induction k with
  | zero => simp [Table.run]
  | succ k ih =>
    rw [Table.run,ih (fun j hj=>acts j (by omega))]
    simp [Table.step,live,acts k (by omega),Int.add_mul,add_assoc]

theorem seek [DecidableEq R] (G : Graph R Q) (start pc : Option Q) (x : Word) (b : Bank R) :
    let v := at_ b (target G pc)
    (table G start).run (live (memory x b) 0 (.seek pc)) v=live (memory x b) v (.seek pc) := by
  let v:=at_ b (target G pc)
  have h := walk (table G start) (memory x b) 0 (.seek pc) .right v
  simp only [Direction.offset,mul_one,zero_add] at h
  exact h fun j hj=>by change j<at_ b (target G pc) at hj; simp [table,busy_memory,hj]

theorem home [DecidableEq R] (G : Graph R Q) (start : Option Q) (cont : Option (Option Q))
    (a : ℤ→Cell R) (orig : ∀j,(a j).origin=decide (j=0)) (p : ℕ) :
    (table G start).run (live a p (.home cont)) (p+1)=⟨0,resume cont,a⟩ := by
  have h := walk (table G start) a p (.home cont) .left p
  simp only [Direction.offset,mul_neg,mul_one,add_neg_cancel] at h
  rw [Table.run,h (fun j hj=>by have ne : (p:ℤ) + -(j:ℤ) ≠ 0 := by omega
                                simp [table,orig,ne])]
  simp [Table.step,table,live,orig,Direction.offset]

end PhysicalPnp.HistoryWriter.Stream.Tape
