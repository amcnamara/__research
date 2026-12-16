import SafeFindLoop

namespace SafeFind

theorem inspect.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → Batch}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => inspect (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × Batch => inspect p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold inspect
  find_prog

theorem arrange.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Source} {x5 : X → History} {x6 : X → Bank}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) (hx6 : Prog x6) :
    Prog (fun a => arrange (x1 a) (x2 a) (x3 a) (x4 a) (x5 a) (x6 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Source × History × Bank => arrange p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 (Prog.pair hx5 hx6)))))
  unfold arrange
  find_prog

theorem record.program {X : Type} [Wire X]
    {x1 : X → History} {x2 : X → Action}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => record (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : History × Action => record p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold record
  find_prog


def twice (x : ℕ × ℕ × ℕ) := x.2.2 * 2

theorem doubling (i j : ℕ) : advance (fun _ => 1) twice i j = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [advance,ih,Nat.pow_succ]; rfl

/-- The bound is on 2^D, not just on D. No loop reads the bound. -/
theorem width_code {D : Schedule} (cd : Prog D) (hd : Limited (fun n => 2^D n)) :
    Prog (fun n => 2^D n) := by
  obtain ⟨b,hb⟩ := hd
  have fit : Fits D (fun _ => 1) twice := by
    refine ⟨b,?_⟩
    intro i j hj
    rw [doubling,wt_num]
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj).trans (hb i)
  have aux := Prog.loop cd Prog.lit (show Prog twice by unfold twice; find_prog) fit
  simpa only [doubling] using aux

theorem issue_code {S D : Schedule} (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) :
    Prog (fun p : Source × History => issue S D p.1 p.2) := by
  have n : Prog (fun p : Source × History => p.1.1) := by find_prog
  have src : Prog (fun p : Source × History => p.1) := by find_prog
  have hist : Prog (fun p : Source × History => p.2) := by find_prog
  have s := Prog.seq cs n
  have d := Prog.seq cd n
  have price := Prog.seq (width_code cd hd) n
  exact arrange.program s d
    (Prog.plus (Prog.plus Prog.lit (Prog.times n price)) Prog.lit)
    src hist (report.program n s hist)

/-- Only the selected branch can run the rule, once on the stored request. -/
theorem act_code {rule : Rule} (cr : Prog rule) : Prog (act rule) := by
  have issued : Prog (fun o : Order => o.2.1) := by find_prog
  have edges : Prog (fun o : Order => o.2.1.2.2.2) := by find_prog
  have send := validate.program edges (Prog.seq cr issued)
  exact Prog.test (p:=fun o : Order => o.1)
    (Prog.left Prog.same) (Prog.pair send Prog.lit)
    (Prog.right (Prog.right Prog.same))

theorem move_code {rule : Rule} {S D : Schedule} (cr : Prog rule) (cs : Prog S)
    (cd : Prog D) (hd : Limited (fun n => 2^D n)) :
    Prog (fun p : Source × History => move S D rule p.1 p.2) :=
  Prog.seq (act_code cr) (issue_code cs cd hd)

theorem step_code {rule : Rule} {S D : Schedule} (cr : Prog rule) (cs : Prog S)
    (cd : Prog D) (hd : Limited (fun n => 2^D n)) : Prog (step S D rule) := by
  have src : Prog (fun x : Source × ℕ × State => x.1) := by find_prog
  have state : Prog (fun x : Source × ℕ × State => x.2.2) := by find_prog
  have hist := Prog.left (Prog.right state)
  have event := Prog.seq (move_code cr cs cd hd) (Prog.pair src hist)
  exact Prog.test (Prog.left state) (record.program hist event) state

theorem fuel_code : Prog fuel := by
  unfold fuel
  find_prog

#print axioms step_code
end SafeFind
