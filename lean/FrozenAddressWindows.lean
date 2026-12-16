import Std.Tactic

namespace FrozenAddress

/-!
Centered tapes. Index zero is the head. Halting configurations can be
held fixed up to the external cutoff. There is no oracle transition.
-/
variable {State Tape Sym : Type}

structure Conf (State Tape Sym : Type) where
  state : State
  tape : Tape → Int → Sym

structure Action (State Tape Sym : Type) where
  state : State
  write : Tape → Sym
  dir : Tape → Int
  lower : ∀ j, -1 ≤ dir j
  upper : ∀ j, dir j ≤ 1

abbrev Control (State Tape Sym : Type) :=
  State → (Tape → Sym) → Action State Tape Sym

variable (p : Control State Tape Sym)

def act (x : Conf State Tape Sym) := p x.state fun j => x.tape j 0

def step (x : Conf State Tape Sym) : Conf State Tape Sym :=
  let d := act p x
  ⟨d.state, fun j i =>
    if i + d.dir j = 0 then d.write j else x.tape j (i + d.dir j)⟩

def run (x : Conf State Tape Sym) : Nat → Conf State Tape Sym
  | 0 => x
  | n+1 => run (step p x) n

/-- Offsets of cells read in the first n moves from the cut. -/
def sees (x : Conf State Tape Sym) (j : Tape) (i : Int) : Nat → Prop
  | 0 => False
  | n+1 => i = 0 ∨ sees (step p x) j (i - (act p x).dir j) n

theorem radius (x : Conf State Tape Sym) (j : Tape) (i : Int) (n : Nat)
    (h : sees p x j i n) : -(n : Int) < i ∧ i < n := by
  induction n generalizing x i with
  | zero => exact False.elim h
  | succ n ih =>
    rw [sees] at h
    rcases h with rfl | future
    · omega
    have := ih _ _ future
    have := (act p x).lower j
    have := (act p x).upper j
    omega

/-- Agreement only on the first run's accessed cells suffices even if
the head motion and tape updates depend on the input. -/
theorem accessed (x y : Conf State Tape Sym) (n : Nat)
    (s : x.state = y.state)
    (values : ∀ j i, sees p x j i n → x.tape j i = y.tape j i) :
    (run p x n).state = (run p y n).state := by
  induction n generalizing x y with
  | zero => exact s
  | succ n ih =>
    have reads : (fun j => x.tape j 0) = (fun j => y.tape j 0) := by
      funext j
      exact values j 0 (by simp [sees])
    have a : act p x = act p y := by unfold act; rw [s, reads]
    rw [run, run]
    apply ih
    · simp only [step, a]
    intro j i later
    simp only [step, ← a]
    split
    · rfl
    apply values
    rw [sees]
    right
    simpa using later

theorem window (x y : Conf State Tape Sym) (n : Nat)
    (s : x.state = y.state)
    (values : ∀ j i, -(n : Int) < i → i < n → x.tape j i = y.tape j i) :
    (run p x n).state = (run p y n).state := by
  apply accessed p x y n s
  intro j i hit
  exact values j i (radius p x j i n hit).1 (radius p x j i n hit).2

abbrev View := List (Option Bool)

def expand : View → List (List Bool)
  | [] => [[]]
  | some b :: v => (expand v).map (b :: ·)
  | none :: v => (expand v).map (false :: ·) ++ (expand v).map (true :: ·)

def gaps : View → Nat
  | [] => 0
  | some _ :: v => gaps v
  | none :: v => gaps v + 1

theorem extensions (v : View) : (expand v).length = 2 ^ gaps v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    cases i <;> simp [expand, gaps, ih, Nat.pow_succ, Nat.mul_two]

theorem lengthLE {α : Type} [DecidableEq α] {xs ys : List α}
    (nodup : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh, clean⟩ := List.nodup_cons.mp nodup
    have mem : a ∈ ys := sub (by simp)
    have tail : l ⊆ ys.erase a := by
      intro z hz
      have ne : z ≠ a := by intro eq; subst z; exact fresh hz
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hz]))
    have le := ih clean tail
    have pos : ys.length ≠ 0 := by
      intro zero
      rw [List.eq_nil_of_length_eq_zero zero] at mem
      cases mem
    rw [List.length_erase_of_mem mem] at le
    simp only [List.length_cons]
    omega

/-- Each view returns a definite answer on at least q addresses.
A full table counted here agrees on all the definite answers of at
least one view, with arbitrary outcomes on the hidden addresses. -/
theorem capacity (bank : List View) (d q : Nat) (tables : List (List Bool))
    (live : ∀ v ∈ bank, v.length = d ∧ q + gaps v ≤ d)
    (distinct : tables.Nodup)
    (hit : ∀ t ∈ tables, ∃ v ∈ bank, t ∈ expand v) :
    tables.length ≤ bank.length * 2^(d-q) := by
  have bound : (bank.flatMap expand).length ≤ bank.length * 2^(d-q) := by
    clear hit
    induction bank with
    | nil => simp
    | cons v r ih =>
      have small := (live v (by simp)).2
      have rest := ih (fun w hw => live w (by simp [hw]))
      have le : 2 ^ gaps v ≤ 2 ^ (d-q) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul, extensions]
      omega
  exact Nat.le_trans (lengthLE distinct (fun {_} h => List.mem_flatMap.mpr (hit _ h))) bound

end FrozenAddress

#print axioms FrozenAddress.accessed
#print axioms FrozenAddress.window
#print axioms FrozenAddress.capacity
