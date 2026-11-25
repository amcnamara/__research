import PhysicalPnp.HistoryWriterStreamCompose

/-! Compositional finite cursor programs. Every primitive and branch executes
on the ordinary one-head tape through the checked stream compiler. The
public state is the cursor bank and the bits emitted so far. -/
namespace PhysicalPnp.RingTape

open HistoryWriter.Stream

inductive Budget
  | num (n : ℕ)
  | input
  | add (a b : Budget)
  | mul (a b : Budget)

instance : OfNat Budget k := ⟨.num k⟩
instance : Add Budget := ⟨.add⟩
instance : Mul Budget := ⟨.mul⟩

@[simp] def Budget.eval : Budget → ℕ → ℕ
  | .num k,_ => k
  | .input,n => n
  | .add a b,n => a.eval n+b.eval n
  | .mul a b,n => a.eval n*b.eval n

noncomputable def Budget.polynomial : Budget → Polynomial ℕ
  | .num k => Polynomial.C k
  | .input => Polynomial.X
  | .add a b => a.polynomial+b.polynomial
  | .mul a b => a.polynomial*b.polynomial

@[simp] theorem Budget.value (c : Budget) (n : ℕ) : c.polynomial.eval n=c.eval n := by
  induction c with
  | num k => simp [Budget.polynomial]
  | input => simp [Budget.polynomial]
  | add a b ha hb => simp [Budget.polynomial,ha,hb]
  | mul a b ha hb => simp [Budget.polynomial,ha,hb]

@[simp] theorem Budget.numeral (k n : ℕ) : (OfNat.ofNat k : Budget).eval n=k := rfl
@[simp] theorem Budget.add_value (a b : Budget) (n : ℕ) : (a+b).eval n=a.eval n+b.eval n := rfl
@[simp] theorem Budget.mul_value (a b : Budget) (n : ℕ) : (a*b).eval n=a.eval n*b.eval n := rfl

structure Program (R : Type) [DecidableEq R] where
  Label : Type
  [finiteLabel : Fintype Label]
  code : Graph R Label
  entry : Option Label
  run : Word → Bank R → Bank R
  clock : Budget
  changed : List R
  keeps : ∀w b i,i∉changed → (run w b).reg i=b.reg i
  executes : ∀w b,∃t≤clock.eval w.length,Path code w entry b t none (run w b)

variable {R : Type} [DecidableEq R]

def skip : Program R where
  Label := Empty
  code := Empty.elim
  entry := none
  run := fun _ b => b
  clock := 0
  changed := []
  keeps := by simp
  executes := fun _ b => ⟨0,by simp,.nil none b⟩

def inc (r : R) : Program R where
  Label := Unit
  code := fun _ => .point r (fun _ => .bump none)
  entry := some ()
  run := fun _ b => set b r (b.reg r+1)
  clock := 1
  changed := [r]
  keeps := by intro w b i h;simp [HistoryWriter.Stream.set,Function.update_of_ne (by simpa using h : i≠r)]
  executes := fun _ _ => ⟨1,by simp,.step (.nil _ _)⟩

def clear (r : R) : Program R where
  Label := Unit
  code := fun _ => .point r (fun _ => .reset none)
  entry := some ()
  run := fun _ b => set b r 0
  clock := 1
  changed := [r]
  keeps := by intro w b i h;simp [HistoryWriter.Stream.set,Function.update_of_ne (by simpa using h : i≠r)]
  executes := fun _ _ => ⟨1,by simp,.step (.nil _ _)⟩

def emit (v : Bool) : Program R where
  Label := Unit
  code := fun _ => .emit v none
  entry := some ()
  run := fun _ b => push b v
  clock := 1
  changed := []
  keeps := by intros;rfl
  executes := fun _ _ => ⟨1,by simp,.step (.nil _ _)⟩

def seq (a b : Program R) : Program R where
  Label := a.Label ⊕ b.Label
  finiteLabel := by letI := a.finiteLabel;letI := b.finiteLabel;infer_instance
  code := Compose.seq a.code b.code b.entry
  entry := Compose.toSecond b.entry a.entry
  run := fun w s => b.run w (a.run w s)
  clock := a.clock+b.clock
  changed := a.changed++b.changed
  keeps := by
    intro w s i h
    obtain ⟨ha,hb⟩ := (show i∉a.changed ∧ i∉b.changed by simpa only [List.mem_append,not_or] using h)
    rw [b.keeps _ _ _ hb,a.keeps _ _ _ ha]
  executes := by
    intro w s
    obtain ⟨i,hi,one⟩ := a.executes w s
    obtain ⟨j,hj,two⟩ := b.executes w (a.run w s)
    exact ⟨i+j,by simpa using Nat.add_le_add hi hj,Compose.seq_paths one two⟩

private def branchCode (r : R) (f : View R→Bool) (a b : Program R) :
    Graph R (Unit ⊕ (a.Label ⊕ b.Label))
  | .inl _ => .point r (fun v => .stay (if f v then a.entry.map (Sum.inr ∘ Sum.inl)
                                          else b.entry.map (Sum.inr ∘ Sum.inr)))
  | .inr (.inl q) => (a.code q).map (Option.map (Sum.inr ∘ Sum.inl))
  | .inr (.inr q) => (b.code q).map (Option.map (Sum.inr ∘ Sum.inr))

def branch (r : R) (f : View R→Bool) (a b : Program R) : Program R where
  Label := Unit ⊕ (a.Label ⊕ b.Label)
  finiteLabel := by letI := a.finiteLabel;letI := b.finiteLabel;infer_instance
  code := branchCode r f a b
  entry := some (.inl ())
  run := fun w s => if f (view w s r) then a.run w s else b.run w s
  clock := a.clock+b.clock+1
  changed := a.changed++b.changed
  keeps := by
    intro w s i h
    obtain ⟨ha,hb⟩ := (show i∉a.changed ∧ i∉b.changed by simpa only [List.mem_append,not_or] using h)
    split
    · apply a.keeps _ _ _ ha
    · apply b.keeps _ _ _ hb
  executes := by
    intro w s
    cases h : f (view w s r) with
    | false =>
      obtain ⟨t,bound,path⟩ := b.executes w s
      have lifted := path.rename (F:=branchCode r f a b) (Sum.inr ∘ Sum.inr)
        (Option.map (Sum.inr ∘ Sum.inr)) (fun _ => rfl) (fun _ => rfl)
      refine ⟨t+1,by change t+1≤a.clock.eval w.length+b.clock.eval w.length+1;omega,?_⟩
      apply Path.step
      simpa only [branchCode,next,h,Bool.false_eq_true,if_false,Option.map_none] using lifted
    | true =>
      obtain ⟨t,bound,path⟩ := a.executes w s
      have lifted := path.rename (F:=branchCode r f a b) (Sum.inr ∘ Sum.inl)
        (Option.map (Sum.inr ∘ Sum.inl)) (fun _ => rfl) (fun _ => rfl)
      refine ⟨t+1,by change t+1≤a.clock.eval w.length+b.clock.eval w.length+1;omega,?_⟩
      apply Path.step
      simpa only [branchCode,next,h,if_true,Option.map_none] using lifted

theorem writes [Fintype R] (a : Program R) :
    MachineReduction.Writes (fun w => (a.run w (zero R)).out) := by
  letI := a.finiteLabel
  apply HistoryWriter.Stream.writes a.code a.entry _ a.clock.polynomial
  intro w
  obtain ⟨t,ht,h⟩ := a.executes w (zero R)
  exact ⟨t,by simpa only [Budget.value] using ht,_,h,rfl⟩

end PhysicalPnp.RingTape
