import PhysicalPnp.HistoryWriterStreamGrid

/-! Native emission of the complete input-sign prefix of a SAT instance.
The i-th public name has i+1 zero digits followed by one, in the parser's
little-endian grammar; its numerical value is 2^(i+1). This leaves every
odd address free for other tableau variables. -/

namespace PhysicalPnp.HistoryWriter.Stream.Pins

open private bank fst_cursor snd_cursor set_row set_col single delim from PhysicalPnp.HistoryWriterStreamGrid
open private frame from PhysicalPnp.HistoryCNF

def data (x : Word) (i : ℕ) := x[i]?.getD false
def name (i : ℕ) : Word := false :: (List.replicate i false ++ [true])

def records (x : Word) : ℕ→ℕ→BinarySATRaw.Formula
  | _,0=>[]
  | i,n+1=>[(name i,data x i)] :: records x (i+1) n

def file (x : Word) := BinarySATRaw.code (records x 0 x.length)

def zeros : ℕ→Word | 0=>[] | n+1=>true::false::zeros n
def header (b : Bool) : Word := [true,true,b,true,false]
def tail : Word := [true,true,false,false]

private theorem digits (i : ℕ) :
    BinarySATRaw.digitsCode (List.replicate i false ++ [true])=zeros i ++ [true,true,false] := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [List.replicate_succ]
    change true::false::BinarySATRaw.digitsCode (List.replicate i false ++ [true])=_
    rw [ih]; rfl

private theorem record_bits (i : ℕ) (b : Bool) (rest : Word) :
    true :: (BinarySATRaw.clauseCode [(name i,b)] ++ rest) = header b ++ zeros i ++ tail ++ rest := by
  change true::true::b::(BinarySATRaw.digitsCode (name i) ++ [false]) ++ rest=_
  change true::true::b::((true::false::BinarySATRaw.digitsCode (List.replicate i false ++ [true])) ++ [false]) ++ rest=_
  rw [digits]
  simp [header,tail,List.append_assoc]

private theorem number_aux (i : ℕ) :
    (List.replicate i false ++ [true]).foldr Nat.bit 0=2^i := by
  induction i with
  | zero=>rfl
  | succ i ih=>simp [List.replicate_succ,Nat.bit,←Nat.two_mul,ih,pow_succ,Nat.mul_comm]

theorem number (i : ℕ) : (name i).foldr Nat.bit 0=2^(i+1) := by
  rw [name,List.foldr_cons,number_aux]
  simp [Nat.bit,pow_succ,Nat.mul_comm]

theorem parse (x : Word) : HistoryCNF.parse (file x)=some (BinarySATRaw.meaning (records x 0 x.length)) :=
  BinarySATRaw.parse_code _

/-- Every ordinary literal record has the sign of its own raw input bit. -/
theorem numeric (x : Word) (i k : ℕ) :
    BinarySATRaw.meaning (records x i k)=List.ofFn (fun j : Fin k=>
      [(2^(i+j.val+1),data x (i+j.val))]) := by
  induction k generalizing i with
  | zero=>rfl
  | succ k ih=>
    rw [List.ofFn_succ]
    change [(BinarySATRaw.value (name i,data x i))] :: BinarySATRaw.meaning (records x (i+1) k)=_
    simp [BinarySATRaw.value,number,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem verdict (x : Word) (a : ℕ→Bool) :
    (BinarySATRaw.meaning (records x 0 x.length)).eval a=true ↔
      ∀i : Fin x.length, a (2^(i.val+1))=x[i.val] := by
  rw [numeric]
  simp [Std.Sat.CNF.eval,List.forall_mem_ofFn_iff,data]

theorem address_separate (i j : ℕ) : 2^(i+1)≠2*j+1 := by rw [pow_succ]; omega

theorem bit_length (x : Word) : (file x).length=x.length^2+8*x.length+1 := by
  have zeroes (k : ℕ) : (zeros k).length=2*k := by
    induction k with
    | zero=>rfl
    | succ k ih=>simp [zeros,ih]; omega
  have total (i k : ℕ) : (BinarySATRaw.code (records x i k)).length=k^2+(2*i+8)*k+1 := by
    induction k generalizing i with
    | zero=>simp [records,BinarySATRaw.code,frame]
    | succ k ih=>
      change (true :: (BinarySATRaw.clauseCode [(name i,data x i)] ++ BinarySATRaw.code (records x (i+1) k))).length=_
      rw [record_bits]
      simp [header,tail,zeroes,ih]
      ring
  simpa [file] using total 0 x.length

inductive State | outer | head (bit : Bool) (i : Fin 5) | inner | digit (second : Bool)
  | tail (i : Fin 4) | bump | finish
  deriving Fintype, DecidableEq

private def after (i : Fin n) (more : Fin n→State) (done_ : State) :=
  if h : i.val+1<n then more ⟨i.val+1,h⟩ else done_

def graph : Graph Bool State
  | .outer => .point false (fun v=>match v.raw with
      | .bit b=>.stay (some (.head b 0)) | _=>.stay (some .finish))
  | .head b i => .emit (![true,true,b,true,false] i) (some (after i (.head b) .inner))
  | .inner => .point true (fun v=>if v.right (some false) then .bump (some (.digit false)) else .reset (some (.tail 0)))
  | .digit false => .emit true (some (.digit true))
  | .digit true => .emit false (some .inner)
  | .tail i => .emit (![true,true,false,false] i) (some (after i .tail .bump))
  | .bump => .point false (fun _=>.bump (some .outer))
  | .finish => .emit false none

private theorem head_run (x : Word) (i : ℕ) (ys : Word) (v : Bool) :
    Path graph x (some (.head v 0)) (bank i 0 ys) 5 (some .inner) (bank i 0 (ys++header v)) := by
  iterate 5 apply Path.step
  change Path graph x (some .inner) (bank i 0 (((((ys++[true])++[true])++[v])++[true])++[false])) 0 _ _
  simp [header,List.append_assoc]; exact .nil _ _

private theorem zeros_run (x : Word) (i j k : ℕ) (span : j+k=i) (ys : Word) :
    Path graph x (some .inner) (bank i j ys) (3*k+1) (some (.tail 0)) (bank i 0 (ys++zeros k)) := by
  induction k generalizing j ys with
  | zero =>
    simp at span
    subst j
    simp only [Nat.mul_zero,Nat.zero_add,zeros,List.append_nil]
    apply single; simp [graph,next,view,at_]
  | succ k ih =>
    have lt : j<i := by omega
    have bump : next x (bank i j ys) (graph .inner)=(some (.digit false),bank i (j+1) ys) := by
      simp [graph,next,view,at_,lt]
    have pair : Path graph x (some .inner) (bank i j ys) 3 (some .inner) (bank i (j+1) (ys++[true,false])) := by
      apply Path.step; rw [bump]; apply Path.step; apply Path.step
      change Path graph x (some .inner) (bank _ _ ((ys++[true])++[false])) 0 _ _
      simp [List.append_assoc]; exact .nil _ _
    have rest := ih (j+1) (by omega) (ys++[true,false])
    have time : 3+(3*k+1)=3*(k+1)+1 := by omega
    simpa [time,zeros,List.append_assoc] using pair.append rest

private theorem tail_run (x : Word) (i : ℕ) (ys : Word) :
    Path graph x (some (.tail 0)) (bank i 0 ys) 5 (some .outer) (bank (i+1) 0 (ys++tail)) := by
  iterate 5 apply Path.step
  change Path graph x (some .outer)
    (set (bank i 0 ((((ys++[true])++[true])++[false])++[false])) false (i+1)) 0 _ _
  simp [set_row,tail,List.append_assoc]; exact .nil _ _

private theorem raw (x : Word) (i : ℕ) (lt : i<x.length) : layout x [] i=.bit (data x i) := by
  have h : i<(x.map Mark.bit).length := by simpa using lt
  have nonneg : ¬(i:ℤ)<0 := by omega
  simp [layout,nonneg,List.getElem?_append_left h,List.getElem?_eq_getElem lt,data]

private theorem rows_run (x : Word) (i k : ℕ) (end_ : i+k=x.length) (ys : Word) :
    ∃u≤k*(3*x.length+12)+2, Path graph x (some .outer) (bank i 0 ys) u none
      (bank x.length 0 (ys++BinarySATRaw.code (records x i k))) := by
  induction k generalizing i ys with
  | zero =>
    simp at end_
    subst i
    refine ⟨2,by simp,?_⟩
    have done_ : next x (bank x.length 0 ys) (graph .outer)=(some .finish,bank x.length 0 ys) := by
      simp [graph,next,view,(delim x x.length).mpr rfl]
    apply Path.step; rw [done_]; apply Path.step; exact .nil _ _
  | succ k ih =>
    have lt : i<x.length := by omega
    let v:=data x i
    have first : Path graph x (some .outer) (bank i 0 ys) 1 (some (.head v 0)) (bank i 0 ys) := by
      apply single; simp [graph,next,view,raw x i lt,v]
    let mid:=ys++header v
    let fin:=mid++zeros i
    obtain ⟨u,hu,rest⟩ := ih (i+1) (by omega) (fin++tail)
    have path := (((first.append (head_run x i ys v)).append (zeros_run x i 0 i (by omega) mid)).append
      (tail_run x i fin)).append rest
    refine ⟨1+5+(3*i+1)+5+u,?_,?_⟩
    · rw [Nat.add_mul,one_mul]; omega
    · change Path graph x _ _ _ none (bank x.length 0 (ys ++ true :: (BinarySATRaw.clauseCode
        [(name i,v)] ++ BinarySATRaw.code (records x (i+1) k))))
      rw [record_bits]
      simpa [mid,fin,List.append_assoc] using path

noncomputable def ticks : Polynomial ℕ := Polynomial.X*(3*Polynomial.X+12)+2

theorem writes : MachineReduction.Writes file := by
  apply Stream.writes graph (some .outer) file ticks
  intro x
  obtain ⟨u,hu,h⟩ := rows_run x 0 x.length (by omega) []
  have z : bank 0 0 []=zero Bool := by unfold bank zero; congr 1; funext b; cases b <;> rfl
  exact ⟨u,by simpa [ticks] using hu,_,by simpa [file,z] using h,rfl⟩

end PhysicalPnp.HistoryWriter.Stream.Pins
