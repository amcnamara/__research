import PhysicalPnp.FixedSearchDotSpacer
import PhysicalPnp.BinarySATCursors
import PhysicalPnp.FixedSearchLastScanner

/-! A fixed two-cursor reader for the first spaced dot-witness question.
The right cursor seeks a ternary row, then reads four gate rows per data
literal. The left cursor reads each unit once. Every live instruction
advances one of the two cursors on the original marked file. -/
namespace PhysicalPnp.FixedSearch.DotFirstReader

open BinarySATCursors (Streams)

inductive Info where
  | empty | unary (sign : Bool) | binary | triple (third : Bool)
  deriving DecidableEq, Fintype, Repr

def addSign : Info → Bool → Info
  | .empty, b => .unary b
  | .unary _, _ => .binary
  | .binary, b => .triple b
  | .triple b, _ => .triple b

inductive Phase where
  | boot | hunt | data (parity : Bool) | second (parity value : Bool) | third (parity value : Bool)
  | fourth (parity : Bool) | nextGate (parity : Bool)
  deriving DecidableEq, Fintype, Repr

def side : Phase → Bool
  | .boot | .data _ => false
  | _ => true

def dispatch : Phase → Info → Bool ⊕ Phase
  | .boot, .unary false => .inr .hunt
  | .hunt, .triple _ => .inr (.data false)
  | .hunt, _ => .inr .hunt
  | .data p, .unary a => .inr (.second p a)
  | .second p a, .triple _ => .inr (.third p a)
  | .third p a, .triple b => .inr (.fourth (p ^^ (a && b)))
  | .fourth p, .triple _ => .inr (.nextGate p)
  | .nextGate p, .triple _ => .inr (.data p)
  | .nextGate p, _ => .inl p
  | _, _ => .inl false

inductive Lex where
  | row | lits (i : Info) | sign (i : Info) | tag (i : Info) | digit (i : Info)
  deriving DecidableEq, Fintype, Repr

abbrev Mode := Phase × Lex

def start (p : Phase) : Mode := (p,.row)

def onBit (q : Mode) (v : Bool) : Bool ⊕ Mode :=
  match q.2, v with
  | .row, true => .inr (q.1,.lits .empty)
  | .row, false => .inl false
  | .lits i, true => .inr (q.1,.sign i)
  | .lits i, false => (dispatch q.1 i).map id start
  | .sign i, b => .inr (q.1,.tag (addSign i b))
  | .tag i, true => .inr (q.1,.digit i)
  | .tag i, false => .inr (q.1,.lits i)
  | .digit i, _ => .inr (q.1,.tag i)

def advance (b : Bool) : BinarySATCursors.Update Bool := fun r => (r,r == b)

def program : BinarySATCursors.Program Bool Mode where
  start := start .boot
  act q heads := match heads (side q.1) with
    | .bit v => match onBit q v with
      | .inl answer => .stop answer
      | .inr z => .next z (advance (side q.1))
    | _ => .stop false

def weight (s : Streams Bool) := (s false).length + (s true).length

private theorem decreases (q r : Mode) (s : Streams Bool) (f : BinarySATCursors.Update Bool)
    (act : program.act q (BinarySATCursors.read s) = .next r f) :
    weight (BinarySATCursors.update f s) < weight s := by
  cases h : BinarySATCursors.read s (side q.1) with
  | blank => simp [program,h] at act
  | delimiter => simp [program,h] at act
  | bit v =>
    cases cmd : onBit q v with
    | inl z => simp [program,h,cmd] at act
    | inr z =>
      simp only [program,h,cmd,BinarySATCursors.Action.next.injEq] at act
      rw [← act.2]
      have nonempty : s (side q.1) ≠ [] := by
        intro no
        simp [BinarySATCursors.read,no] at h
      have pos := List.length_pos_iff.mpr nonempty
      cases b : side q.1 <;> simp [b, weight, BinarySATCursors.update, advance, List.length_tail] at pos ⊢ <;> omega

theorem instruction_bound {q s u b} (run : BinarySATCursors.Runs program q s u b) : u ≤ weight s+1 := by
  induction run with
  | halt => omega
  | next a _ ih => have := decreases _ _ _ _ a; omega

theorem total (q : Mode) (s : Streams Bool) : ∃ u b, BinarySATCursors.Runs program q s u b := by
  generalize h : weight s = t
  induction t using Nat.strong_induction_on generalizing q s with
  | h t ih =>
    cases a : program.act q (BinarySATCursors.read s) with
    | stop b => exact ⟨1,b,.halt a⟩
    | next r f =>
      obtain ⟨u,b,run⟩ := ih _ ((decreases _ _ _ _ a).trans_le h.le) r _ rfl
      exact ⟨u+1,b,.next a run⟩

def execute : ℕ → Mode → Streams Bool → Bool
  | 0, _, _ => false
  | u+1, q, s => match program.act q (BinarySATCursors.read s) with
    | .stop b => b
    | .next r f => execute u r (BinarySATCursors.update f s)

private theorem execute_run {q s u b} (run : BinarySATCursors.Runs program q s u b) (t : ℕ) (enough : u ≤ t) :
    execute t q s = b := by
  induction run generalizing t with
  | halt a => cases t with
    | zero => omega
    | succ t => simp [execute,a]
  | next a _ ih => cases t with
    | zero => omega
    | succ t => simp only [execute,a]; exact ih t (by omega)

def initial (w : Word) : Streams Bool := fun _ => BinarySATCursors.raw w []

private theorem weight_initial (w : Word) : weight (initial w) = 2*(w.length+1) := by
  simp [weight, initial, BinarySATCursors.raw]; omega

def ordinary (w : Word) := execute (2*w.length+3) program.start (initial w)

theorem output_of_run (w : Word) {u b} (run : BinarySATCursors.Runs program program.start (initial w) u b) :
    ordinary w = b := by
  have := instruction_bound run
  rw [weight_initial] at this
  exact execute_run run _ (by omega)

noncomputable def machine := BinarySATCursors.machine program

theorem native (w : Word) : (machine.run (machine.initial w []) (4*(w.length+2)^2)).control = .halt (ordinary w) := by
  obtain ⟨u,b,run⟩ := total program.start (initial w)
  rw [output_of_run w run]
  have sim := BinarySATCursors.runs program w [] run
  apply machine.halt_persists _ _ sim
  have h := instruction_bound run
  rw [weight_initial] at h
  simp only [List.length_nil, Nat.add_zero]
  calc
    _ ≤ 2*(2*(w.length+2))*(w.length+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    _ = _ := by ring

theorem ordinary_inP : InP ordinary :=
  ⟨machine, Last.clock, fun w => by rw [Last.clock_eval]; exact native w⟩

end PhysicalPnp.FixedSearch.DotFirstReader
