import PhysicalPnp.BinarySATWindows

/-! A fixed three-cursor scanner. The saved key points to the digits of
the first name. Scanning a new name resets the comparison cursor to that
key while the main cursor continues forward. The verdict is the negation
of the last matching literal's sign. -/
namespace PhysicalPnp.FixedSearch.Last

open BinarySATWindows (Stride window)
open BinarySATCursors (Streams)

inductive Reg | scan | key | cmp deriving Fintype, DecidableEq
inductive Mode | start | first | top (last : Bool) | clause (last : Bool)
  | name (last sign matched : Bool) deriving Fintype
inductive Edit | one | two | saveKey | resetCmp | digit (advance : Bool)

structure Snap where
  main : List Mark
  key : List Mark
  cmp : List Mark

def view (s : Snap) : Streams Reg
  | .scan => s.main | .key => s.key | .cmp => s.cmp

def change : Edit → BinarySATWindows.Change Reg
  | .one,.scan => (.scan,.one)
  | .two,.scan | .resetCmp,.scan | .digit _,.scan => (.scan,.two)
  | .saveKey,_ => (.scan,.one)
  | .resetCmp,.cmp => (.key,.stay)
  | .digit adv,.cmp => (.cmp,if adv then .two else .stay)
  | _,i => (i,.stay)

def applyEdit (s : Snap) : Edit→Snap
  | .one => {s with main:=s.main.tail}
  | .two => {s with main:=s.main.tail.tail}
  | .saveKey => ⟨s.main.tail,s.main.tail,s.main.tail⟩
  | .resetCmp => {s with main:=s.main.tail.tail,cmp:=s.key}
  | .digit adv => {s with main:=s.main.tail.tail,cmp:=if adv then s.cmp.tail.tail else s.cmp}

theorem change_eq (s : Snap) (e : Edit) :
    BinarySATWindows.update (change e) (view s)=view (applyEdit s e) := by
  funext r
  cases e <;> cases r <;> first | rfl | (rename_i b; cases b <;> rfl)

def part : Mark × Mark → Option Bool | (.bit true,.bit b) => some b | _ => none

def action : Mode → (Reg→Mark × Mark) → Bool ⊕ Mode × Edit
  | .start,h => match h .scan with
    | (.bit true,.bit true) => .inr (.first,.two)
    | _ => .inl false
  | .first,h => match (h .scan).1 with
    | .bit b => .inr (.name b b true,.saveKey)
    | _ => .inl false
  | .top last,h => match (h .scan).1 with
    | .bit true => .inr (.clause last,.one)
    | .bit false => .inl (!last)
    | _ => .inl false
  | .clause last,h => match h .scan with
    | (.bit false,_) => .inr (.top last,.one)
    | (.bit true,.bit b) => .inr (.name last b true,.resetCmp)
    | _ => .inl false
  | .name last sign matched,h => match h .scan with
    | (.bit false,_) =>
      .inr (.clause (if matched && decide ((h .cmp).1=.bit false) then sign else last),.one)
    | (.bit true,.bit b) =>
      let d := part (h .cmp)
      .inr (.name last sign (matched && (d==some b)),.digit d.isSome)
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
  obtain ⟨t,run⟩:=rest
  exact ⟨t+1,.next (q':=q') (f:=change e) (by simp [program,h]) (change_eq s e ▸ run)⟩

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

theorem total (q : Mode) (s : Streams Reg) :
    ∃ans t,BinarySATWindows.Runs program q s t ans := by
  generalize hlen : (s .scan).length=n
  induction n using Nat.strong_induction_on generalizing q s with
  | h n ih =>
    cases act : program.act q (window ∘ s) with
    | stop b => exact ⟨b,1,.halt act⟩
    | next q' f =>
      obtain ⟨ans,t,h⟩:=ih _ ((shrink act).trans_le hlen.le) q' _ rfl
      exact ⟨ans,t+1,.next act h⟩

noncomputable def machine : Machine := BinarySATWindows.machine program
noncomputable def clock : Polynomial ℕ := 4*(Polynomial.X+2)^2

theorem clock_eval (n : ℕ) : clock.eval n=4*(n+2)^2 := by simp [clock]

theorem within (x : Word) {ans : Bool} {t : ℕ}
    (run : BinarySATWindows.Runs program .start (fun _=>BinarySATCursors.raw x []) t ans) :
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt ans := by
  have native:=BinarySATWindows.runs program x [] run
  have small:=instruction_bound run
  simp only [BinarySATCursors.raw,List.map_nil,List.length_append,List.length_cons,List.length_nil,
    List.length_map] at small
  apply machine.halt_persists (t:=2*(2*t)*(x.length+[].length+2)) _ _ native
  rw [clock_eval]
  simp only [List.length_nil,Nat.add_zero]
  calc
    _ ≤ (2*(2*(x.length+2)))*(x.length+2) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small))
    _ = _ := by ring

theorem halts_all (x : Word) : ∃b,(machine.run (machine.initial x []) (clock.eval x.length)).control=.halt b := by
  obtain ⟨b,_,h⟩:=total .start (fun _=>BinarySATCursors.raw x [])
  exact ⟨b,within x h⟩

end PhysicalPnp.FixedSearch.Last
