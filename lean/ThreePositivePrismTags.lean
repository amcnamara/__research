import Std

/-! Service occurrences and their two auxiliary tag columns on a measured prism. -/
namespace ThreePositivePrismTags
abbrev Triple := Bool × Bool × Bool

def E (x u v : Bool) := x.toNat + u.toNat + v.toNat == 1

theorem occurrence (x y u v : Bool) (a : E x u v = true) (b : E y u v = true) :
    x = y := by
  revert a b
  cases x <;> cases y <;> cases u <;> cases v <;> decide

def ok (x : Triple) := E x.1 x.2.1 x.2.2

def states : List Triple :=
  [(true,false,false),(false,true,false),(false,false,true)]

theorem allStates (u : Triple) : u ∈ states ↔ ok u = true := by
  obtain ⟨a,b,c⟩ := u
  cases a <;> cases b <;> cases c <;> decide

def tags (x : Triple) : List (Triple × Triple) :=
  states.flatMap fun u =>
    (states.filter fun v =>
      E x.1 u.1 v.1 && E x.2.1 u.2.1 v.2.1 && E x.2.2 u.2.2 v.2.2
    ).map fun v => (u,v)

theorem two (x : Triple) :
    (tags x).length = if ok x then 2 else 0 := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> decide

def fillings : List Triple → List (List (Triple × Triple))
  | [] => [[]]
  | x :: xs => (tags x).flatMap fun uv => (fillings xs).map (uv :: ·)

theorem productCount (xs : List Triple) :
    (fillings xs).length = if xs.all ok then 2^xs.length else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have count (l : List (Triple × Triple)) :
        (l.flatMap fun uv => (fillings xs).map (uv :: ·)).length =
          l.length * (fillings xs).length := by
      induction l with
      | nil => simp
      | cons z zs h =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, h,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [Nat.add_comm]
    rw [fillings, count, ih, two]
    cases a : ok x <;> cases b : xs.all ok <;> simp [a,b,Nat.pow_succ,Nat.mul_comm]

#print axioms occurrence
#print axioms allStates
#print axioms two
#print axioms productCount
end ThreePositivePrismTags
