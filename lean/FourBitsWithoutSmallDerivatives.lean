/-!
The ranks below are used through two consequences. A column supported
on two rows is zero, and a column contained in a plane through zero
inside the chosen three-space is zero. The first assertion is also
applied to the sum of two prefix flips.
-/
namespace FourBitsWithoutSmallDerivatives

inductive Row (I : Type) where
  | guard (i : I)
  | left
  | right

open Row
variable {I A : Type}

def Wide (z : A) (c : Row I → A) :=
  ∀ r s, (∀ k, k ≠ r → k ≠ s → c k = z) → ∀ k, c k = z

structure Early (z b d : A) (i : I) (c : Row I → A) : Prop where
  other : ∀ j, j ≠ i → c (guard j) = z
  first : c left = z ∨ c left = b
  second : c right = z ∨ c right = d
  live : c (guard i) ≠ z
  wide : Wide z c

theorem both {z b d : A} {i : I} {c : Row I → A} (e : Early z b d i c) :
    c left = b ∧ c right = d := by
  constructor
  · rcases e.first with h|h
    · apply False.elim
      apply e.live
      apply e.wide (guard i) right
      intro k a r
      cases k with
      | guard j => exact e.other j (fun eq => a (congrArg guard eq))
      | left => exact h
      | right => exact False.elim (r rfl)
    · exact h
  · rcases e.second with h|h
    · apply False.elim
      apply e.live
      apply e.wide (guard i) left
      intro k a r
      cases k with
      | guard j => exact e.other j (fun eq => a (congrArg guard eq))
      | left => exact False.elim (r rfl)
      | right => exact h
    · exact h

/-- The two extra derivatives would cancel on the sum of distinct flips. -/
theorem unique_prefix [DecidableEq I] {z b d : A} {i j : I} {c f : Row I → A}
    (e : Early z b d i c) (h : Early z b d j f)
    (add : A → A → A) (cancel : ∀ a, add a a = z)
    (zero : ∀ a, add a z = a) (wide : Wide z (fun k => add (c k) (f k))) :
    i = j := by
  have outside : ∀ k, k ≠ guard i → k ≠ guard j → add (c k) (f k) = z := by
    intro k p q
    cases k with
    | guard m =>
      rw [e.other m (fun eq => p (congrArg guard eq)),
          h.other m (fun eq => q (congrArg guard eq)),cancel]
    | left => rw [(both e).1,(both h).1,cancel]
    | right => rw [(both e).2,(both h).2,cancel]
  have r := wide _ _ outside (guard i)
  by_cases eq : i = j
  · exact eq
  · change add (c (guard i)) (f (guard i)) = z at r
    rw [h.other i eq,zero] at r
    exact False.elim (e.live r)

variable {V : Type}

structure Projection (I V A : Type) where
  z : A
  bit : A → Bool
  add : A → A → A
  sum : V → V → V
  bit_add : ∀ a b, bit (add a b) = (bit a ^^ bit b)
  col : V → Row I → A
  linear : ∀ v w k, col (sum v w) k = add (col v k) (col w k)
  vertical : ∀ v, (∀ k, bit (col v k) = false) → ∀ k, col v k = z
  first : I
  pivot : I
  bound : ∀ v i, i ≠ first → i ≠ pivot → bit (col v (guard i)) = false

variable (P : Projection I V A)

def code (v : V) : Bool × Bool × Bool × Bool :=
  (P.bit (P.col v (guard P.first)), P.bit (P.col v (guard P.pivot)),
   P.bit (P.col v left), P.bit (P.col v right))

/-- Equality of the four recorded bits makes the sum a common period. -/
theorem four_bits [DecidableEq I] {v w : V} (same : code P v = code P w) (k : Row I) :
    P.col (P.sum v w) k = P.z := by
  have agree : ∀ r, P.bit (P.col v r) = P.bit (P.col w r) := by
    intro r
    cases r with
    | left => exact congrArg (fun p => p.2.2.1) same
    | right => exact congrArg (fun p => p.2.2.2) same
    | guard i =>
      by_cases a : i = P.first
      · rw [a]
        exact congrArg Prod.fst same
      by_cases b : i = P.pivot
      · rw [b]
        exact congrArg (fun p => p.2.1) same
      exact (P.bound v i a b).trans (P.bound w i a b).symm
  apply P.vertical
  intro r
  rw [P.linear,P.bit_add,agree r]
  cases P.bit (P.col w r) <;> rfl

#print axioms both
#print axioms unique_prefix
#print axioms four_bits
end FourBitsWithoutSmallDerivatives
