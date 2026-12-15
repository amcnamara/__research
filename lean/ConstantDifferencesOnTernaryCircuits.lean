import Std

namespace ConstantDifferences

abbrev F := Fin 3

def D {ι : Type} (x : ι → Nat → F) (i : ι) (j : Nat) : F :=
  x i (j+1) - x i j

def iter {ι : Type} : Nat → (ι → Nat → F) → ι → Nat → F
  | 0, x => x
  | t+1, x => iter t (D x)

variable {ι : Type}

theorem compose (m n : Nat) (x : ι → Nat → F) :
    iter (m+n) x = iter m (iter n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ t ih => exact ih (D x)

theorem third : ∀ a b c d : F,
    ((d-c)-(c-b))-((c-b)-(b-a))=d-a := by decide

theorem jump (k : Nat) (x : ι → Nat → F) (i : ι) (j : Nat) :
    iter (3^k) x i j = x i (j+3^k) - x i j := by
  induction k generalizing x j with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, show 3^k * 3 = 3^k + 3^k + 3^k by omega, compose, compose]
    simp only [ih, Nat.add_assoc]
    exact third _ _ _ _

theorem nextZero (a b : F) (h : a-b=0) : a=b := by
  revert h b a
  decide

theorem descend (good : (ι → Nat → F) → Prop)
    (closed : ∀ x, good x → good (D x))
    (flat : ∀ x, good x → (∀ i j, D (D x) i j = 0) → ∀ i j, D x i j = 0)
    (x : ι → Nat → F) (hx : good x)
    (t : Nat) (ht : ∀ i j, iter t x i j = 0) : ∀ i j, D x i j = 0 := by
  induction t generalizing x with
  | zero =>
    change ∀ i j, x i j = 0 at ht
    intro i j
    unfold D
    rw [ht, ht]
    rfl
  | succ t ih => exact flat x hx (ih (D x) (closed x hx) ht)

theorem periodic (good : (ι → Nat → F) → Prop)
    (closed : ∀ x, good x → good (D x))
    (flat : ∀ x, good x → (∀ i j, D (D x) i j = 0) → ∀ i j, D x i j = 0)
    (k : Nat) (x : ι → Nat → F) (hx : good x)
    (wrap : ∀ i j, x i (j+3^k) = x i j) : ∀ i j, x i (j+1) = x i j := by
  have h : ∀ i j, iter (3^k) x i j = 0 := by
    intro i j
    rw [jump, wrap]
    exact (by decide : ∀ a : F, a-a=0) _
  intro i j
  exact nextZero _ _ (descend good closed flat x hx _ h i j)

theorem afterPin (m d k l r : Nat) (b : 4*(k+l) ≤ 2*d)
    (u : m+1+d/2 ≤ r+k+l) : m ≤ r-1 := by omega

#print axioms jump
#print axioms periodic
#print axioms afterPin

end ConstantDifferences
