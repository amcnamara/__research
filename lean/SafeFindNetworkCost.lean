import SafeFindRows

namespace SafeFind.Strip

theorem up.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => up (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => up p) ?_ hx1
  unfold up
  find_prog

theorem down.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => down (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => down p) ?_ hx1
  unfold down
  find_prog

theorem neg.program {X : Type} [Wire X]
    {x1 : X → Literal}
    (hx1 : Prog x1) :
    Prog (fun a => neg (x1 a)) := by
  refine Prog.seq (g:=fun p : Literal => neg p) ?_ hx1
  unfold neg
  find_prog

theorem read.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => read (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Word × Literal => read p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold read
  find_prog

theorem gate.program {X : Type} [Wire X]
    {x1 : X → Literal} {x2 : X → Literal} {x3 : X → Bool} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => gate (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : Literal × Literal × Bool × Word => gate p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold gate
  find_prog

theorem value.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Gate}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => value (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Word × Gate => value p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold value
  find_prog

theorem push.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Gate}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => push (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Word × Gate => push p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold push
  find_prog

theorem gateRows.program {X : Type} [Wire X]
    {x1 : X → Gate}
    (hx1 : Prog x1) :
    Prog (fun a => gateRows (x1 a)) := by
  refine Prog.seq (g:=fun p : Gate => gateRows p) ?_ hx1
  unfold gateRows
  find_prog

def feed (x : (Word × Net) × ℕ × Word) :=
  push x.2.2 (x.1.2.getD x.2.1 (0,false,up 0,up 0))

theorem feed_exec (x : Word × Net) (j : ℕ) (hj : j ≤ x.2.length) :
    advance Prod.fst feed x j = execute x.1 (x.2.take j) := by
  induction j with
  | zero => simp [advance]
  | succ j ih =>
    have lt : j<x.2.length := hj
    rw [advance,ih (by omega),List.take_succ_eq_append_getElem lt]
    simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil,feed,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]

theorem feed_fits : Fits (fun x : Word × Net => x.2.length) Prod.fst feed := by
  refine ⟨2*Bound.arg,?_⟩
  intro x j hj
  rw [feed_exec x j hj,wt_word,exec_size,List.length_take,Bound.mul_eval,Bound.arg_eval,
    wt_pair,wt_word]
  have := length_le_wt x.2
  change _ ≤ 2*_
  omega

theorem execute.program {X : Type} [Wire X] {w : X → Word} {l : X → Net}
    (hw : Prog w) (hl : Prog l) : Prog (fun a => execute (w a) (l a)) := by
  have cg := Prog.loop (by find_prog) (by find_prog) (by unfold feed; find_prog) feed_fits
  refine Prog.seq (g:=fun x : Word × Net => execute x.1 x.2) ?_ (Prog.pair hw hl)
  refine Prog.pointwise cg ?_
  intro x
  rw [feed_exec _ _ le_rfl,List.take_length]

#print axioms execute.program
#print axioms gate_law
end SafeFind.Strip
