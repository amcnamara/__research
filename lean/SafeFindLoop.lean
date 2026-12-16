import SafeFindAct

/-! An open state carries just the chronological history. A closed
state keeps the last history and at most one checked original word. -/
namespace SafeFind

abbrev State := Bool × History × Answer

def beginState (_ : Source) : State := (true,[],[])

def record (h : History) (a : Action) : State :=
  if a.1.isEmpty then (false,h,a.2) else (true,h ++ a.1,[])

def step (S D : Schedule) (rule : Rule) (x : Source × ℕ × State) : State :=
  let p := x.1
  let y := x.2.2
  let h := y.2.1
  if y.1 then record h (move S D rule p h) else y

def run (S D : Schedule) (rule : Rule) (p : Source) : ℕ → State :=
  advance beginState (step S D rule) p

def due (S D : Schedule) (rule : Rule) (p : Source) (i : ℕ) :=
  let y := run S D rule p i
  y.1 && (issue S D p y.2.1).1

def fuel (p : Source) := (edges p.1).length + 1

def solve (S D : Schedule) (rule : Rule) (p : Source) : Answer :=
  (run S D rule p (fuel p)).2.2

structure Inv (p : Source) (cond : Prop) (i : ℕ) (y : State) : Prop where
  legal : Legal p.1 y.2.1
  checked : Checked p y.2.2
  current : y.1 = true → y.2.1.length = i
  alive : cond → Live p [] → y.1 = true → Live p y.2.1
  found : cond → Live p [] → y.1 = false → y.2.2 ≠ []

variable {p : Source} {h : History} {S D : Schedule} {rule : Rule}
  {i : ℕ} {y : State} {cond : Prop}

theorem Inv.hold (ok : Inv p cond i y) (done : y.1 = false) :
    Inv p cond (i+1) y :=
  ⟨ok.legal,ok.checked,by simp [done],ok.alive,ok.found⟩

theorem Inv.write (ok : Inv p cond i y) (go : y.1 = true)
    {a : Action} (out : Progress p y.2.1 cond a) :
    Inv p cond (i+1) (record y.2.1 a) := by
  rcases out with ⟨halt,checked,won⟩|⟨b,rfl,full,nextLive⟩
  · simp only [record,halt,List.isEmpty_nil,↓reduceIte]
    exact ⟨ok.legal,checked,by simp,by simp,fun c l _ => won c (ok.alive c l go)⟩
  · simp only [record,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    exact ⟨ok.legal.snoc full,by simp [Checked],by simp [ok.current go],
      fun c l _ => nextLive c (ok.alive c l go),by simp⟩

@[simp] theorem run_zero (S D : Schedule) (rule : Rule) (p : Source) :
    run S D rule p 0 = (true,[],[]) := rfl

theorem run_succ (S D : Schedule) (rule : Rule) (p : Source) (i : ℕ) :
    run S D rule p (i+1) = step S D rule (p,i,run S D rule p i) := rfl

theorem invariant (pos : 0<S p.1) (D : Schedule) (rule : Rule) (i : ℕ) :
    Inv p (SafeAt S D rule p) i (run S D rule p i) := by
  induction i with
  | zero =>
    rw [run_zero]
    exact ⟨by simp [Legal,InRange],by simp [Checked],by simp,fun _ h _ => h,by simp⟩
  | succ i ih =>
    rw [run_succ]
    unfold step
    dsimp only
    cases flag : (run S D rule p i).1
    · exact ih.hold flag
    · exact ih.write flag (progress pos ih.legal)

theorem stopped (pos : 0<S p.1) (D : Schedule) (rule : Rule) :
    (run S D rule p (fuel p)).1 = false := by
  have inv := invariant (p:=p) pos D rule (fuel p)
  by_contra bad
  have len := inv.current (by simpa using bad)
  have bound := Legal.length (p:=p) inv.legal
  rw [len,fuel,number_edges] at bound
  omega

theorem request_trace (pos : 0<S p.1) (ask : due S D rule p i = true) :
    i < p.1.choose 2 ∧
    ∃ h r g, (issue S D p (run S D rule p i).2.1).2.1 = (p,h,r,g) ∧
      Ready (S p.1) (D p.1) p h r g ∧ (SafeAt S D rule p → Live p [] → Live p h) := by
  obtain ⟨go,send⟩ := Bool.and_eq_true _ _ |>.mp ask
  have inv := invariant (p:=p) pos D rule i
  have len := inv.current go
  have small := call_before_last (p:=p) (D:=D) pos inv.legal send
  obtain ⟨r,g,query,hq⟩ := public_call S D pos inv.legal send
  exact ⟨len ▸ small,_,r,g,query,hq,fun c x => inv.alive c x go⟩

theorem verified (pos : 0<S p.1) (D : Schedule) (rule : Rule) :
    Checked p (solve S D rule p) :=
  (invariant (p:=p) pos D rule (fuel p)).checked

theorem succeeds_at (pos : 0<S p.1) (safe : SafeAt S D rule p) (yes : ∃ w, Good p w) :
    ∃ w ∈ solve S D rule p, Good p w := by
  have i := invariant (p:=p) pos D rule (fuel p)
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (i.found safe (live_start.mpr yes)
    (stopped pos D rule))
  exact ⟨w,hw,i.checked.2 w hw⟩

theorem succeeds (pos : 0<S p.1) (safe : Safe S D rule) (yes : ∃ w, Good p w) :
    ∃ w ∈ solve S D rule p, Good p w :=
  succeeds_at pos (safe p) yes

theorem rejects (pos : 0<S p.1) (D : Schedule) (rule : Rule)
    (no : ¬∃ w, Good p w) : solve S D rule p = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr fun w hw =>
    no ⟨w,(verified (p:=p) pos D rule).2 w hw⟩

#print axioms request_trace
#print axioms succeeds
#print axioms rejects
end SafeFind
