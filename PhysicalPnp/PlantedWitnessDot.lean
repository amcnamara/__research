import PhysicalPnp.PlantedWitness
import PhysicalPnp.FixedSearchDotExperiment
import PhysicalPnp.FixedSearchDotWitnessSolve

/-! Two planting laws on exactly the same public inner-product files.
A ternary coordinate specifies either a disabled edge, an enabled edge with
zero jump, or an enabled edge with unit jump. An independent binary choice
fills the right-hand bit on disabled edges. -/
namespace PhysicalPnp.PlantedWitness.Dot

open QuantumRawParity (Bits)
open FixedSearch

abbrev Trit (n : ℕ) := Fin n → Fin 3
abbrev Seed (n : ℕ) := Fin n → Fin 3 × Bool

def enabled (t : Fin 3) := decide (t≠0)
def jump (t : Fin 3) := decide (t=2)
def rightBit (t : Fin 3 × Bool) := if t.1=0 then t.2 else jump t.1

def a (s : Seed n) : Bits n := fun i => enabled (s i).1
def b (s : Seed n) : Bits n := fun i => rightBit (s i)
def labels (s : Seed n) : Trit n := fun i => (s i).1
def full (t : Trit n) := DotWitness.join (ParityWitness.witness (fun i => jump (t i))) (fun i => enabled (t i))

private theorem bit_product : ∀e : Fin 3 × Bool, (enabled e.1 && rightBit e) = jump e.1 := by decide

theorem full_eq (s : Seed n) : DotWitness.witness (a s) (b s) = full (labels s) := by
  have eq : DotWitness.products (a s) (b s) = fun i => jump (s i).1 := funext (fun i => bit_product (s i))
  rw [DotWitness.witness,eq]; rfl

private theorem read_jump (v : Bits n) (i : Fin n) :
    (ParityWitness.witness v i.castSucc ^^ ParityWitness.witness v i.succ) = v i := by
  unfold ParityWitness.witness
  rw [ClauseOverlapLadder.path_step]
  simp [ClauseOverlapLadder.next]

theorem full_injective (n : ℕ) : Function.Injective (@full n) := by
  intro t u same
  have key : Function.Injective (fun z : Fin 3 => (enabled z,jump z)) := by decide
  funext i
  apply key
  apply Prod.ext
  · simpa [full] using congrFun same (DotWitness.data i)
  · have eq := congrArg (fun f : Bits (DotWitness.width n) =>
      f (DotWitness.node i.castSucc) ^^ f (DotWitness.node i.succ)) same
    simpa [full,read_jump] using eq

private theorem checked (a b : Bits n) :
    check (DotWitness.file a b) (List.ofFn (DotWitness.witness a b))=true := by
  rw [←DotWitness.solve_file]
  exact (check_iff _ _).mpr (DotWitness.packed_accepts a b)

/-- Independent fair left and right data words induce the uniform law on raw files. -/
def independent (n : ℕ) : Generator (Bits n × Bits n) where
  file := DotExperiment.raw
  plant p := List.ofFn (DotWitness.witness p.1 p.2)
  checked p := checked p.1 p.2

/-- Uniform trits specify the full planted model. The independent remaining
coin in each coordinate can select a compatible raw right word. -/
def uniformPlant (n : ℕ) : Generator (Seed n) where
  file s := DotWitness.file (a s) (b s)
  plant s := List.ofFn (full (labels s))
  checked s := full_eq s ▸ checked (a s) (b s)

private def choices (left right : Bool) : Finset (Fin 3 × Bool) :=
  Finset.univ.filter (fun e => (enabled e.1,rightBit e)=(left,right))

private theorem choice_count (left right : Bool) : (choices left right).card = if left then 2 else 1 := by
  cases left <;> cases right <;> decide

private theorem file_equal (s : Seed n) (x y : Bits n) : (uniformPlant n).file s=DotWitness.file x y ↔
    (a s,b s)=(x,y) := by
  change DotExperiment.raw (a s,b s) = DotExperiment.raw (x,y) ↔ _
  exact (DotExperiment.raw_injective n).eq_iff

/-- Each actual raw file is weighted by an extra factor of two for every
true left operand. All files remain attainable. -/
theorem file_count (x y : Bits n) :
    (fiber (uniformPlant n) (DotWitness.file x y)).card = 2^(Finset.univ.filter (fun i => x i)).card := by
  have eq : fiber (uniformPlant n) (DotWitness.file x y) =
      Fintype.piFinset (fun i => choices (x i) (y i)) := by
    ext s
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset,choices,
      file_equal]
    constructor
    · intro same i
      exact Prod.ext (congrFun (congrArg Prod.fst same) i) (congrFun (congrArg Prod.snd same) i)
    · intro same
      exact Prod.ext (funext (fun i => congrArg Prod.fst (same i)))
        (funext (fun i => congrArg Prod.snd (same i)))
  rw [eq,Fintype.card_piFinset]
  simp_rw [choice_count]
  rw [←Finset.prod_filter]; simp

/-- Under independent left and right data, the same file has exactly one seed. -/
theorem independent_count (x y : Bits n) :
    (fiber (independent n) (DotWitness.file x y)).card = 1 := by
  have eq : fiber (independent n) (DotWitness.file x y) = {(x,y)} := by
    ext p
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    change DotExperiment.raw p = DotExperiment.raw (x,y) ↔ _
    exact (DotExperiment.raw_injective n).eq_iff
  rw [eq,Finset.card_singleton]

private def choicesFor (t : Fin 3) := (Finset.univ : Finset (Fin 3 × Bool)).filter (fun e => e.1=t)

private theorem choicesFor_count : ∀ t : Fin 3, (choicesFor t).card=2 := by decide

/-- Exactly 2ⁿ seeds produce each distinct possible full planted witness. -/
theorem witness_count (t : Trit n) :
    (Finset.univ.filter (fun s : Seed n => (uniformPlant n).plant s=List.ofFn (full t))).card=2^n := by
  have eq : Finset.univ.filter (fun s : Seed n => (uniformPlant n).plant s=List.ofFn (full t)) =
      Fintype.piFinset (fun i => choicesFor (t i)) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset,choicesFor]
    change (List.ofFn (full (labels s)) = List.ofFn (full t)) ↔ _
    rw [List.ofFn_injective.eq_iff,(full_injective n).eq_iff]
    exact funext_iff
  rw [eq,Fintype.card_piFinset]; simp [choicesFor_count]

def public (x : Bits n) : Finset Word := Finset.univ.image (fun y => DotWitness.file x y)

theorem public_card (x : Bits n) : (public x).card=2^n := by
  have inj : Function.Injective (fun y => DotWitness.file x y) :=
    fun _ _ h => congrArg Prod.snd (DotExperiment.raw_injective n (a₁:=(x,_)) (a₂:=(x,_)) h)
  rw [public,Finset.card_image_of_injective _ inj]
  simp [Bits]

/-- The public event 'the entire left word is x' compares distributions on
the same distinct raw files, even when the right side varies freely. -/
theorem event_count (x : Bits n) :
    (Finset.univ.filter (fun s : Seed n => (uniformPlant n).file s∈public x)).card =
      2^n*2^(Finset.univ.filter (fun i => x i)).card := by
  rw [←Finset.sum_card_fiberwise_eq_card_filter]
  change (∑w∈public x,(fiber (uniformPlant n) w).card)=_
  have inj : Function.Injective (fun y => DotWitness.file x y) :=
    fun _ _ h => congrArg Prod.snd (DotExperiment.raw_injective n (a₁:=(x,_)) (a₂:=(x,_)) h)
  rw [public,Finset.sum_image]
  · simp [file_count,Bits]
  · intro y _ z _ eq; exact inj eq

theorem sizes (n : ℕ) : Fintype.card (Seed n)=6^n ∧ (DotExperiment.population n).card=4^n ∧
    Fintype.card (Trit n)=3^n := by
  simp [Seed,Trit,DotExperiment.population_card,pow_mul]

/-- Both sampling laws present exactly the same 4ⁿ distinct raw files. -/
theorem same_files (n : ℕ) : files (uniformPlant n)=DotExperiment.population n := by
  ext w
  simp only [files,DotExperiment.population,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,rfl⟩; exact ⟨(a s,b s),rfl⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    have nonempty : 0 < (fiber (uniformPlant n) (DotWitness.file x y)).card := by
      rw [file_count]; positivity
    obtain ⟨s,present⟩ := Finset.card_pos.mp nonempty
    exact ⟨s,(Finset.mem_filter.mp present).2⟩

def eventSeeds (n : ℕ) (v : Bool) :=
  Finset.univ.filter (fun s : Seed n => (uniformPlant n).file s ∈ public (fun _ : Fin n => v))

theorem extreme_counts (n : ℕ) :
    (eventSeeds n false).card=2^n ∧ (eventSeeds n true).card=4^n := by
  unfold eventSeeds
  rw [event_count,event_count]
  simp [←mul_pow]

/-- For n>0 the two events are equally likely under uniform distinct files.
Planting a uniform distinct witness strictly reduces the first event's
probability and strictly increases the second's. -/
theorem opposite_bias (n : ℕ) (pos : 0<n) :
    (eventSeeds n false).card*(DotExperiment.population n).card <
        (public (fun _ : Fin n => false)).card*Fintype.card (Seed n) ∧
    (public (fun _ : Fin n => true)).card*Fintype.card (Seed n) <
        (eventSeeds n true).card*(DotExperiment.population n).card := by
  rw [(extreme_counts n).1,(extreme_counts n).2,(sizes n).1,(sizes n).2.1,public_card,public_card]
  simp only [←mul_pow]
  exact ⟨Nat.pow_lt_pow_left (by decide) pos.ne',Nat.pow_lt_pow_left (by decide) pos.ne'⟩

end PhysicalPnp.PlantedWitness.Dot
