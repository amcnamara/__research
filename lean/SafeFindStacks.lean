import SafeFindSerialize

/-! A machine with three bit stacks and finite control. The control
names below are lists of pending instructions. They range over a fixed
finite set for any one program. A tick needs just one head and performs
at most one push or pop. Missing inputs stick. -/
namespace SafeFind.Stacks

abbrev Memory := List Bool × List Bool × List Bool
inductive Port where | data | left | right

def push (i : Port) (b : Bool) (m : Memory) : Memory := match i with
  | .data => (b::m.1,m.2)
  | .left => (m.1,b::m.2.1,m.2.2)
  | .right => (m.1,m.2.1,b::m.2.2)

def pop (i : Port) (m : Memory) : Option (Bool × Memory) := match i with
  | .data => m.1.head?.map (fun b => (b,m.1.tail,m.2))
  | .left => m.2.1.head?.map (fun b => (b,m.1,m.2.1.tail,m.2.2))
  | .right => m.2.2.head?.map (fun b => (b,m.1,m.2.1,m.2.2.tail))

@[simp] theorem pop_push (i : Port) (b : Bool) (m : Memory) :
    pop i (push i b m)=some (b,m) := by cases i <;> rfl

inductive Cmd where
  | skip
  | put (i : Port) (bit : Bool)
  | seq (a b : Cmd)
  | read (i : Port) (ones zeros : Cmd)
  | spin (i : Port) (body : Cmd)

abbrev PC := List Cmd
abbrev State := PC × Memory

def tick : State → State
  | ([],m) => ([],m)
  | (.skip::r,m) => (r,m)
  | (.put i b::r,m) => (r,push i b m)
  | (.seq a b::r,m) => (a::b::r,m)
  | (.read i p q::r,m) =>
    match pop i m with
    | none => (.read i p q::r,m)
    | some (b,y) => ((if b then p else q)::r,y)
  | (.spin i p::r,m) =>
    match pop i m with
    | none => (.spin i p::r,m)
    | some (true,y) => (p::.spin i p::r,y)
    | some (false,y) => (r,y)

def run : ℕ → State → State
  | 0,x => x
  | j+1,x => run j (tick x)

theorem add (m n : ℕ) (x : State) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih => simp only [Nat.succ_add,run,ih]

theorem halted (j : ℕ) (m : Memory) : run j ([],m) = ([],m) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

def Runs (p : Cmd) (x y : Memory) (n : ℕ) : Prop :=
  ∃ k ≤ n, ∀ r : PC, run k (p::r,x) = (r,y)

variable {p q : Cmd} {x y z : Memory} {n t : ℕ} {i : Port}

theorem Runs.done (h : Runs p x y n) : run n ([p],x)=([],y) := by
  obtain ⟨k,l,a⟩ := h
  rw [← Nat.add_sub_of_le l,add,a [],halted]

theorem Runs.slow (h : Runs p x y n) (lt : n≤t) : Runs p x y t := by
  obtain ⟨k,l,a⟩ := h
  exact ⟨_,l.trans lt,a⟩

theorem idle (x : Memory) : Runs .skip x x 1 := ⟨1,le_rfl,fun _ => rfl⟩

theorem record (i : Port) (b : Bool) (x : Memory) :
    Runs (.put i b) x (push i b x) 1 := ⟨1,le_rfl,fun _ => rfl⟩

theorem Runs.thenDo (h : Runs p x y n) (h' : Runs q y z t) :
    Runs (.seq p q) x z (n+t+1) := by
  obtain ⟨m,l,a⟩ := h
  obtain ⟨s,k,b⟩ := h'
  refine ⟨m+s+1,by omega,?_⟩
  intro r
  rw [run,tick,add,a,b]

theorem one (i : Port) (q : Cmd) (h : Runs p x y n) :
    Runs (.read i p q) (push i true x) y (n+1) := by
  obtain ⟨m,l,a⟩ := h
  refine ⟨m+1,by omega,?_⟩
  intro r
  rw [run,tick,pop_push]
  exact a r

theorem zero (i : Port) (p : Cmd) (h : Runs q x y n) :
    Runs (.read i p q) (push i false x) y (n+1) := by
  obtain ⟨m,l,a⟩ := h
  refine ⟨m+1,by omega,?_⟩
  intro r
  rw [run,tick,pop_push]
  exact a r

theorem stop (i : Port) (p : Cmd) (x : Memory) :
    Runs (.spin i p) (push i false x) x 1 := by
  exact ⟨1,le_rfl,fun _ => by rw [run,tick,pop_push]; rfl⟩

theorem more (h : Runs p x y n) (h' : Runs (.spin i p) y z t) :
    Runs (.spin i p) (push i true x) z (n+t+1) := by
  obtain ⟨m,l,a⟩ := h
  obtain ⟨s,k,b⟩ := h'
  refine ⟨m+s+1,by omega,?_⟩
  intro r
  rw [run,tick,pop_push]
  change run (m+s) (p::.spin i p::r,x) = _
  rw [add,a,b]

#print axioms Runs.done
end SafeFind.Stacks
