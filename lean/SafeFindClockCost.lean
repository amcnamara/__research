import SafeFindClock

namespace SafeFind

theorem Bound.program (b : Bound) : Prog b.eval := by
  induction b with
  | arg => exact Prog.same
  | fix _ => exact Prog.lit
  | add _ _ p q => exact p.plus q
  | mul _ _ p q => exact p.times q

namespace Machine

theorem equal.program {X : Type} [Wire X]
    {x1 : X → Tape} {x2 : X → Tape}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => equal (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Tape × Tape => equal p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold equal
  find_prog

theorem sees.program {X : Type} [Wire X]
    {x1 : X → Frame} {x2 : X → Frame}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => sees (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Frame × Frame => sees p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold sees
  find_prog

theorem lookup.program {X : Type} [Wire X]
    {x1 : X → Table} {x2 : X → Frame}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => lookup (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Table × Frame => lookup p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold lookup
  find_prog

theorem update.program {X : Type} [Wire X]
    {x1 : X → Frame} {x2 : X → Frame}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => update (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Frame × Frame => update p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold update
  find_prog

theorem tick.program {X : Type} [Wire X]
    {x1 : X → Table} {x2 : X → Frame}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => tick (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Table × Frame => tick p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold tick
  find_prog

theorem extract.program {X : Type} [Wire X]
    {x1 : X → Frame}
    (hx1 : Prog x1) :
    Prog (fun a => extract (x1 a)) := by
  refine Prog.seq (g:=fun p : Frame => extract p) ?_ hx1
  unfold extract
  find_prog

theorem call_code (c : Table) (b : Bound) : Prog (call c b) := by
  have loadCode : Prog load := by unfold load; find_prog
  have body : Prog (deliver c) := by unfold deliver; find_prog
  have clock : Prog (fun x : Tape => b.eval x.length) :=
    Prog.seq b.program (Prog.length Prog.same)
  have fit : Fits (fun x : Tape => b.eval x.length) load (deliver c) := by
    refine ⟨1+Bound.arg+b*Bound.fix (wt c + 1),?_⟩
    intro x i le
    exact (run_weight c x i).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (le.trans (b.mono (length_le_wt x)))) _)
  exact extract.program (Prog.loop clock loadCode body fit)

#print axioms call_code
end Machine
end SafeFind
