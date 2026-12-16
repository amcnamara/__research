import SafeFindRetained

/-! A signed receipt in the final history. Both the produced file and
the verified word use this run's actual chronological prohibitions. -/
namespace SafeFind.Raw
open Strip Print Trace

def lastFile (p : Source) (h : History) :=
  file (grid p.1) (releases p.1) p h (releases p.1)
def liftLast (p : Source) (h : History) (x : Word) :=
  presented (grid p.1) (releases p.1) p h (releases p.1) x

def receipt (p : Source) (y : State) :=
  let h := y.2.1
  let f := lastFile p h
  (h,f,verify f (y.2.2.map (liftLast p h)))

def ended (S D : Schedule) (rule : Rule) (p : Source) := run S D rule p (fuel p)

def publish (S D : Schedule) (rule : Rule) (p : Source) := receipt p (ended S D rule p)

theorem receipt_code : Prog (fun v : Source × State => receipt v.1 v.2) := by
  unfold receipt lastFile file liftLast presented complete
  find_prog

variable {S D : Schedule} {p : Source} {h : History} {x : Word} {rule : Rule}

theorem publish_code (cr : Prog rule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n) : Prog (publish S D rule) := by
  have beginCode : Prog beginState := by unfold beginState; find_prog
  have doneCode : Prog (ended S D rule) :=
    Prog.loop fuel_code beginCode (step_code cr cs cd hd) (run_fit pos D rule)
  exact receipt_code.seq (Prog.pair Prog.same doneCode)

theorem same_last (shape : Padding.Shape p) (legal : InRange p.1 h) (win : Target p h x) :
    Good (lastFile p h) (liftLast p h x) ∧
    inspectTarget (grid p.1) (releases p.1) p (liftLast p h x)=x := by
  let a := grid p.1
  let l := releases p.1
  have d : Layout p.1 a l := square_layout shape
  have v := emitted (j:=l) shape d legal win.1 (.inr win.2)
  have seen := fills shape d v.rows
  have hit := (seen.same d legal).mpr v
  refine ⟨placed d legal hit,(prev_read hit.printed).trans ?_⟩
  have silent : ∀ i, i<sites a → bit ((emit a l l x).take (names a)) (startT a i+1)=false := by
    intro i hi
    rw [emit,after_rails (lift_size d.pos)]
    exact lift_second (i:=sites a+i) (by omega)
  exact (binary_view seen silent).trans (emit_view d.pos (win.1.1.trans d.square) ..)

theorem receipt_exact (shape : Padding.Shape p) (pos : 0<S p.1) (D : Schedule)
    (rule : Rule) :
    let h := (ended S D rule p).2.1
    (publish S D rule p).2.2 = (solve S D rule p).map (liftLast p h) ∧
      ∀ x∈solve S D rule p, Target p h x ∧ Good (lastFile p h) (liftLast p h x) ∧
        inspectTarget (grid p.1) (releases p.1) p (liftLast p h x)=x := by
  let h := (ended S D rule p).2.1
  have legal : InRange p.1 h := (invariant pos D rule (fuel p)).legal.1
  have full (x) (hx : x∈solve S D rule p) := retained pos hx
  have use (x) (hx : x∈solve S D rule p) := same_last shape legal (full x hx)
  refine ⟨?_,fun x hx => ⟨full x hx,use x hx⟩⟩
  change verify (lastFile p h) ((solve S D rule p).map (liftLast p h))=_
  have sz := (verified (p:=p) pos D rule).1
  rcases rv : solve S D rule p with _ | ⟨u,_|⟨w,l⟩⟩
  · rfl
  · have good := (use u (by simp [rv])).1
    rw [List.map_singleton]
    have e := verify_hit (List.mem_singleton_self _) good
    unfold verify at e ⊢
    rw [List.filter_cons] at e ⊢
    split <;> simp_all
  · simp [rv] at sz

#print axioms receipt_exact
end SafeFind.Raw
