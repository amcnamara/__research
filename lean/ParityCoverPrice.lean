import Std

/-! Pathwise cancellation and the price recurrence for a cover of rare tree labels. -/
namespace ParityCoverPrice

variable {α : Type}

def changes (f : α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys => (f x ^^ f y) ^^ changes f y ys

def lastTest (f : α → Bool) (x : α) : List α → Bool
  | [] => f x
  | y :: ys => lastTest f y ys

theorem telescope (f : α → Bool) (xs : List α) (x : α) :
    (f x ^^ changes f x xs) = lastTest f x xs := by
  induction xs generalizing x with
  | nil => simp [changes, lastTest]
  | cons y ys ih =>
    change (f x ^^ ((f x ^^ f y) ^^ changes f y ys)) = lastTest f y ys
    rw [← ih y]
    cases f x <;> cases f y <;> cases changes f y ys <;> rfl

def mass (f : α → Bool) (xs : List α) : Nat :=
  (xs.map fun x => (f x).toNat).sum

theorem changed_mass (xs : List α) (f g : α → Bool) :
    mass (fun x => f x ^^ g x) xs ≤ mass f xs + mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have e : (f x ^^ g x).toNat ≤ (f x).toNat + (g x).toNat := by
      cases f x <;> cases g x <;> decide
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | h+1, k+1 => choose h (k+1) + choose h k

def price (h : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => price h k + 2^(k+1) * choose h (k+1)

theorem start (k : Nat) : price 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [price, ih, choose]

theorem step (h k : Nat) :
    price (h+1) (k+1) = price h (k+1) + 2 * price h k := by
  induction k with
  | zero => simp [price, choose, Nat.mul_add, Nat.add_assoc]
  | succ k ih =>
    change price (h+1) (k+1) + 2^(k+2) * (choose h (k+2) + choose h (k+1)) =
      price h (k+1) + 2^(k+2) * choose h (k+2) + 2 * price h (k+1)
    rw [ih, Nat.mul_add]
    have e : price h (k+1) = price h k + 2^(k+1) * choose h (k+1) := rfl
    have p : 2 * 2^(k+1) = 2^(k+2) := Nat.pow_succ'.symm
    rw [e, Nat.mul_add 2, ← Nat.mul_assoc 2 (2^(k+1)), p]
    omega

#print axioms telescope
#print axioms changed_mass
#print axioms start
#print axioms step

end ParityCoverPrice
