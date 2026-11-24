import PhysicalPnp.FixedSearchDotGreedyReaderCore

/-! Compile each forward row reader to one ordinary tape machine. Every
live cursor instruction consumes a physical input bit on one of four
cursors. The single-head simulator charges two whole-file sweeps per
instruction, including initialization and halt. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open BinarySATCursors (Streams)

inductive Lex where
  | row | lits (i : Info) | sign (i : Info)
  | tag (i : Info) (s emptyName : Bool) | digit (i : Info) (s : Bool)
  deriving DecidableEq, Fintype, Repr

abbrev Mode (Q : Type) := Q × Lex
def start (p : Q) : Mode Q := (p,.row)

def onBit (P : Driver Q) (q : Mode Q) (v : Bool) : Bool ⊕ Mode Q :=
  match q.2,v with
  | .row,true => .inr (q.1,.lits .empty)
  | .row,false => .inl (P.eof q.1)
  | .lits i,true => .inr (q.1,.sign i)
  | .lits i,false => (P.dispatch q.1 i).map id start
  | .sign i,s => .inr (q.1,.tag i s true)
  | .tag i s z,false => .inr (q.1,.lits (add i s z))
  | .tag i s _,true => .inr (q.1,.digit i s)
  | .digit i s,_ => .inr (q.1,.tag i s false)

def advance (side : Reg) : BinarySATCursors.Update Reg := fun r => (r,r==side)

def program (P : Driver Q) (boot : Q) : BinarySATCursors.Program Reg (Mode Q) where
  start := start boot
  act q heads := match heads (P.side q.1) with
    | .bit v => match onBit P q v with
      | .inl answer => .stop answer
      | .inr z => .next z (advance (P.side q.1))
    | _ => .stop false

def weight (s : Streams Reg) := (s .left).length+(s .right).length+(s .count).length+(s .backup).length

private theorem decreases (P : Driver Q) (boot : Q) (q r : Mode Q) (s : Streams Reg)
    (f : BinarySATCursors.Update Reg) (act : (program P boot).act q (BinarySATCursors.read s)=.next r f) :
    weight (BinarySATCursors.update f s)<weight s := by
  cases h : BinarySATCursors.read s (P.side q.1) with
  | blank => simp [program,h] at act
  | delimiter => simp [program,h] at act
  | bit v =>
    cases cmd : onBit P q v with
    | inl z => simp [program,h,cmd] at act
    | inr z =>
      simp only [program,h,cmd,BinarySATCursors.Action.next.injEq] at act
      rw [←act.2]
      have ne : s (P.side q.1)≠[] := by intro empty; simp [BinarySATCursors.read,empty] at h
      have pos := List.length_pos_iff.mpr ne
      cases a : P.side q.1 <;> simp [a,weight,BinarySATCursors.update,advance,List.length_tail] at pos ⊢ <;> omega

theorem instruction_bound {P : Driver Q} {boot q s u b} (run : BinarySATCursors.Runs (program P boot) q s u b) :
    u≤weight s+1 := by
  induction run with
  | halt => omega
  | next a _ ih => have h:=decreases _ _ _ _ _ _ a; omega

private theorem total (P : Driver Q) (boot : Q) (q : Mode Q) (s : Streams Reg) :
    ∃u b,BinarySATCursors.Runs (program P boot) q s u b := by
  generalize h : weight s=t
  induction t using Nat.strong_induction_on generalizing q s with
  | h t ih =>
    cases a : (program P boot).act q (BinarySATCursors.read s) with
    | stop b => exact ⟨1,b,.halt a⟩
    | next r f =>
      obtain ⟨u,b,run⟩ := ih _ ((decreases _ _ _ _ _ _ a).trans_le h.le) r _ rfl
      exact ⟨u+1,b,.next a run⟩

def execute (P : Driver Q) (boot : Q) : ℕ→Mode Q→Streams Reg→Bool
  | 0,_,_ => false
  | u+1,q,s => match (program P boot).act q (BinarySATCursors.read s) with
    | .stop b => b
    | .next r f => execute P boot u r (BinarySATCursors.update f s)

private theorem execute_run {P : Driver Q} {boot q s u b} (run : BinarySATCursors.Runs (program P boot) q s u b)
    (t : ℕ) (enough : u≤t) : execute P boot t q s=b := by
  induction run generalizing t with
  | halt a => cases t with
    | zero => omega
    | succ t => simp [execute,a]
  | next a _ ih => cases t with
    | zero => omega
    | succ t => simp only [execute,a]; exact ih t (by omega)

def initial (w : Word) : Streams Reg := fun _ => BinarySATCursors.raw w []

private theorem weight_initial (w : Word) : weight (initial w)=4*(w.length+1) := by
  simp [weight,initial,BinarySATCursors.raw]; omega

def ordinary (P : Driver Q) (boot : Q) (w : Word) : Bool :=
  execute P boot (4*w.length+5) (start boot) (initial w)

theorem output_of_run {P : Driver Q} {boot u b} (w : Word)
    (run : BinarySATCursors.Runs (program P boot) (start boot) (initial w) u b) : ordinary P boot w=b := by
  have h := instruction_bound run
  rw [weight_initial] at h
  exact execute_run run _ (by omega)

noncomputable def machine [Fintype Q] (P : Driver Q) (boot : Q) := BinarySATCursors.machine (program P boot)

theorem native [Fintype Q] (P : Driver Q) (boot : Q) (w : Word) :
    let M:=machine P boot
    (M.run (M.initial w []) (8*(w.length+2)^2)).control=.halt (ordinary P boot w) := by
  obtain ⟨u,b,run⟩ := total P boot (start boot) (initial w)
  rw [output_of_run w run]
  have sim := BinarySATCursors.runs (program P boot) w [] run
  apply (machine P boot).halt_persists _ _ sim
  have h := instruction_bound run
  rw [weight_initial] at h
  simp only [List.length_nil,Nat.add_zero]
  calc
    _ ≤ 2*(4*(w.length+2))*(w.length+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end PhysicalPnp.FixedSearch.DotGreedyReader
