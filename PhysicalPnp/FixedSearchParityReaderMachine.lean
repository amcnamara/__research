import PhysicalPnp.FixedSearchLastScanner

/-! A uniform scan of a canonical pinned CNF. Save the first literal's
name. In each row, the leading positive literal may start the parity
accumulator when its name matches the saved name. Its second literal
then contributes its sign. Unit rows leave the accumulator unchanged. -/
namespace PhysicalPnp.FixedSearch.ParityReader

open Last (Reg Edit Snap view change applyEdit part)
open BinarySATCursors (Streams)
open BinarySATWindows (window)

structure Acc where
  active : Bool
  parity : Bool
  deriving DecidableEq, Fintype, Repr

inductive Slot where
  | first
  | second (positive found : Bool)
  | later
  deriving DecidableEq, Fintype, Repr

def acceptLiteral (state : Acc × Slot) (sign found : Bool) : Acc × Slot :=
  match state.2 with
  | .first => (state.1,.second sign found)
  | .second positive matched =>
    let active := state.1.active || (positive && matched)
    (⟨active,state.1.parity ^^ (positive && active && sign)⟩,.later)
  | .later => state

inductive Mode where
  | start | first | top (acc : Acc) | clause (state : Acc × Slot)
  | name (state : Acc × Slot) (sign matched : Bool)
  deriving DecidableEq, Fintype

def action : Mode → (Reg→Mark×Mark) → Bool ⊕ Mode×Edit
  | .start,h => match h .scan with
    | (.bit true,.bit true) => .inr (.first,.two)
    | _ => .inl false
  | .first,h => match (h .scan).1 with
    | .bit s => .inr (.name (⟨false,false⟩,.first) s true,.saveKey)
    | _ => .inl false
  | .top acc,h => match (h .scan).1 with
    | .bit true => .inr (.clause (acc,.first),.one)
    | .bit false => .inl acc.parity
    | _ => .inl false
  | .clause state,h => match h .scan with
    | (.bit false,_) => .inr (.top state.1,.one)
    | (.bit true,.bit s) => .inr (.name state s true,.resetCmp)
    | _ => .inl false
  | .name state sign matched,h => match h .scan with
    | (.bit false,_) => .inr (.clause (acceptLiteral state sign (matched && decide ((h .cmp).1=.bit false))),.one)
    | (.bit true,.bit b) =>
      let d := part (h .cmp)
      .inr (.name state sign (matched && (d==some b)),.digit d.isSome)
    | _ => .inl false

def program : BinarySATWindows.Program Reg Mode where
  start := .start
  act q h := match action q h with
    | .inl b => .stop b
    | .inr (m,e) => .next m (change e)

abbrev Halts (q : Mode) (s : Snap) (answer : Bool) :=
  ∃t,BinarySATWindows.Runs program q (view s) t answer

theorem stopped {q s ans} (h : action q (window ∘ view s)=.inl ans) : Halts q s ans :=
  ⟨1,.halt (by simp [program,h])⟩

theorem takeStep {q s q' e ans} (h : action q (window ∘ view s)=.inr (q',e))
    (rest : Halts q' (applyEdit s e) ans) : Halts q s ans := by
  obtain ⟨t,run⟩ := rest
  exact ⟨t+1,.next (q':=q') (f:=change e) (by simp [program,h]) (Last.change_eq s e ▸ run)⟩

private theorem shrink {q q' : Mode} {s : Streams Reg} {f}
    (h : program.act q (window ∘ s)=.next q' f) :
    (BinarySATWindows.update f s .scan).length < (s .scan).length := by
  cases cmd : action q (window ∘ s) with
  | inl b => simp [program,cmd] at h
  | inr y =>
    rcases y with ⟨m,e⟩
    have mem : s .scan≠[] := by
      intro empty
      cases q <;> simp [action,Function.comp_apply,empty,window] at cmd
    have pos := List.length_pos_iff.mpr mem
    simp only [program,cmd,BinarySATWindows.Action.next.injEq] at h
    rw [←h.2]
    cases e <;> simp [BinarySATWindows.update,change,BinarySATWindows.shift,List.length_tail] <;> omega

theorem instruction_bound {q s t ans} (h : BinarySATWindows.Runs program q s t ans) :
    t≤(s .scan).length+1 := by
  induction h with
  | halt => omega
  | next act _ ih => have _:=shrink act; omega

private theorem total (q : Mode) (s : Streams Reg) :
    ∃ans t,BinarySATWindows.Runs program q s t ans := by
  generalize len : (s .scan).length=n
  induction n using Nat.strong_induction_on generalizing q s with
  | h n ih =>
    cases act : program.act q (window ∘ s) with
    | stop b => exact ⟨b,1,.halt act⟩
    | next q' f =>
      obtain ⟨ans,t,h⟩ := ih _ ((shrink act).trans_le len.le) q' _ rfl
      exact ⟨ans,t+1,.next act h⟩

noncomputable def machine : Machine := BinarySATWindows.machine program
noncomputable abbrev clock := Last.clock

theorem within (x : Word) {ans : Bool} {t : ℕ}
    (run : BinarySATWindows.Runs program .start (fun _=>BinarySATCursors.raw x []) t ans) :
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt ans := by
  have native := BinarySATWindows.runs program x [] run
  have small := instruction_bound run
  simp only [BinarySATCursors.raw,List.map_nil,List.length_append,List.length_cons,List.length_nil,
    List.length_map] at small
  apply machine.halt_persists (t:=2*(2*t)*(x.length+[].length+2)) _ _ native
  rw [Last.clock_eval]
  simp only [List.length_nil,Nat.add_zero]
  calc
    _ ≤ 2*(2*(x.length+2))*(x.length+2) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small))
    _ = _ := by ring

theorem halts_all (x : Word) : ∃b,(machine.run (machine.initial x []) (4*(x.length+2)^2)).control=.halt b := by
  obtain ⟨b,_,run⟩ := total .start (fun _=>BinarySATCursors.raw x [])
  exact ⟨b,Last.clock_eval x.length ▸ within x run⟩

end PhysicalPnp.FixedSearch.ParityReader
