import PhysicalPnp.FixedProgramCpu

/-! Compile a finite list of named Boolean memory operations to the one
fixed processor. Every named access walks out from zero and returns. -/
namespace PhysicalPnp.FixedProgram

structure Bank (I : Type) where
  acc : Bool
  mem : I → Bool

structure Access (I : Type) where
  site : I
  op : Op

def applyAccess [DecidableEq I] (b : Bank I) (a : Access I) : Bank I :=
  ⟨a.op.result b.acc (b.mem a.site),Function.update b.mem a.site (a.op.writes b.acc (b.mem a.site))⟩

def evaluate [DecidableEq I] (as_ : List (Access I)) (b : Bank I) := as_.foldl applyAccess b

@[simp] theorem evaluate_append [DecidableEq I] (ls rs : List (Access I)) (b : Bank I) :
    evaluate (ls++rs) b=evaluate rs (evaluate ls b) := List.foldl_append

def walk (n : ℕ) (d : Move) := List.replicate n (⟨d,.keep⟩ : Cmd)

private theorem walk_run (n : ℕ) (d : Move) (x : Config) :
    run (walk n d) x={x with pos := x.pos + (n:ℤ)*offset d} := by
  induction n generalizing x with
  | zero => simp [walk,run]
  | succ n ih =>
    change run (walk n d) (perform x ⟨d,.keep⟩)=_
    rw [ih]
    cases x
    simp [perform,Op.result,Op.writes,Function.update_eq_self,add_mul]
    omega

def visit (j : ℕ) (op : Op) : List Cmd :=
  walk j .right ++ [⟨.stay,op⟩] ++ walk j .left

theorem visit_length (j : ℕ) (op : Op) : (visit j op).length=2*j+1 := by
  simp [visit,walk]; omega

theorem visit_run (j : ℕ) (op : Op) (r : Bool) (data_ : ℤ→Bool) :
    run (visit j op) ⟨0,r,data_⟩ =
      ⟨0,op.result r (data_ j),Function.update data_ (j:ℤ) (op.writes r (data_ j))⟩ := by
  rw [visit,run_append,run_append,walk_run,walk_run]
  simp [run,perform,offset]

def compile (addr : I → ℕ) (ls : List (Access I)) : List Cmd :=
  ls.flatMap (fun a => visit (addr a.site) a.op)

def Matches (addr : I→ℕ) (x : Config) (b : Bank I) : Prop :=
  x.pos=0 ∧ x.acc=b.acc ∧ ∀i,x.tape (addr i)=b.mem i

theorem matches_step [DecidableEq I] (addr : I ↪ ℕ) (b : Bank I) (a : Access I)
    (x : Config) (h : Matches addr x b) :
    Matches addr (run (visit (addr a.site) a.op) x) (applyAccess b a) := by
  rcases x with ⟨p,r,data_⟩
  obtain ⟨rfl,rfl,agree⟩ := h
  rw [visit_run]
  refine ⟨rfl,congrArg (a.op.result _) (agree a.site),?_⟩
  intro i
  change Function.update data_ (addr a.site : ℤ) _ (addr i) = Function.update b.mem a.site _ i
  by_cases same : i=a.site
  · subst i; simpa using congrArg (a.op.writes _) (agree a.site)
  · have apart : (addr i : ℤ) ≠ addr a.site := by
      exact_mod_cast (fun h => same (addr.injective h) : addr i ≠ addr a.site)
    simpa [Function.update_of_ne apart,Function.update_of_ne same] using agree i

theorem correct [DecidableEq I] (addr : I ↪ ℕ) (ls : List (Access I)) (b : Bank I)
    (x : Config) (h : Matches addr x b) :
    Matches addr (run (compile addr ls) x) (evaluate ls b) := by
  induction ls generalizing x b with
  | nil => exact h
  | cons a ls ih =>
    change Matches _ (run (visit (addr a.site) a.op ++ compile addr ls) x) (evaluate ls (applyAccess b a))
    rw [run_append]
    exact ih (applyAccess b a) _ (matches_step addr b a x h)

theorem compile_bound (addr : I → ℕ) (ls : List (Access I)) (n : ℕ)
    (small : ∀a∈ls,addr a.site≤n) : (compile addr ls).length≤(2*n+1)*ls.length := by
  induction ls with
  | nil => simp [compile]
  | cons a ls ih =>
    have here := small a (by simp)
    have later := ih (fun c hc => small c (by simp [hc]))
    change (visit (addr a.site) a.op ++ compile addr ls).length ≤ (2*n+1)*(ls.length+1)
    rw [List.length_append,visit_length,Nat.mul_add,Nat.mul_one]
    omega

/-- Both storage and physical ticks count the actual issued moves. -/
theorem resources (addr : I → ℕ) (ls : List (Access I)) (n : ℕ) (small : ∀a∈ls,addr a.site≤n) :
    (program (compile addr ls)).length≤3*((2*n+1)*ls.length) ∧
    2*(compile addr ls).length≤2*((2*n+1)*ls.length) := by
  exact ⟨(program_size _).trans (Nat.mul_le_mul_left _ (compile_bound addr ls n small)),
    Nat.mul_le_mul_left _ (compile_bound addr ls n small)⟩

def execution (addr : I→ℕ) (ls : List (Access I)) (x : Config) : ℤ→Cell :=
  let commands := compile addr ls
  evolve rule (line true (tapeImage (program commands) x.pos) x) (2*commands.length)

theorem physical [DecidableEq I] (addr : I ↪ ℕ) (ls : List (Access I)) (b : Bank I)
    (x : Config) (start : Matches addr x b) (i : I) :
    (execution addr ls x (addr i)).2.1=(evaluate ls b).mem i := by
  unfold execution
  rw [public_execution]
  exact (correct addr ls b x start).2.2 i

end PhysicalPnp.FixedProgram
