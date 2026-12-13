import Std

/- A parity system on the projected private starts. The functions here are
   periodic extensions of Boolean arrays. No naming of the torus is needed
   by the actual elimination algorithm. -/
namespace MixedForkTorus

abbrev Plane := Nat → Nat → Bool

def parity (a b c : Bool) := (a.xor b).xor c

def step (d : Nat) (x : Plane) : Plane :=
  fun i j => parity (x i j) (x (i+d) j) (x i (j+d))

private theorem cancel (a b c d e f : Bool) :
    parity (parity a b c) (parity b d e) (parity c e f) = parity a d f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem square (d : Nat) (x : Plane) :
    step d (step d x) = step (d+d) x := by
  funext i j
  simp only [step, Nat.add_assoc]
  exact cancel _ _ _ _ _ _

theorem expand {x y : Plane} (h : step 1 x = step 1 y) (k : Nat) :
    step (2^k) x = step (2^k) y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← square, ← square, ih]

def periodic (d : Nat) (x : Plane) : Prop :=
  (∀ i j, x (i+d) j = x i j) ∧ (∀ i j, x i (j+d) = x i j)

theorem closes {d : Nat} {x : Plane} (p : periodic d x) : step d x = x := by
  funext i j
  rw [step, p.1, p.2]
  cases x i j <;> rfl

theorem unique {k : Nat} {x y : Plane}
    (px : periodic (2^k) x) (py : periodic (2^k) y)
    (h : step 1 x = step 1 y) : x = y := by
  have e := expand h k
  rw [closes px, closes py] at e
  exact e

end MixedForkTorus

#print axioms MixedForkTorus.unique
