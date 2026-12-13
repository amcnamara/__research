import Mathlib.Tactic

namespace SixRegularPrism

/-- A mixed triple with unique exposed head at the indicated bit. -/
abbrev Head (u bit v w : Bool) : Prop := u = bit → v = bit ∨ w = bit

/-- In the order of LOCK in two_directed_choices_at_a_six_regular_mixed_prism_guard. -/
abbrev Lock (a b x y z c d : Bool) : Prop :=
  Head a false b z ∧ Head a true y z ∧
  Head b false x y ∧ Head b true x z ∧
  Head x false c d ∧ Head x true a y ∧
  Head y false z d ∧ Head y true x c ∧
  Head z false x y ∧ Head z true c d

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem table : ∀ a b x y z c d : Bool, Lock a b x y z c d →
    (a = b ∨ (a = true ∧ b = false ∧ c = true ∧ d = false)) ∧
    (c = d → a = c ∧ b = c ∧ x = c ∧ y = c ∧ z = c) := by
  unfold Lock Head
  decide

theorem four : ∀ x y z : Bool, Lock true false x y z true false ↔
    (x = false ∧ y = false ∧ z = true) ∨ (x = false ∧ y = true) ∨
    (x = true ∧ y = false ∧ z = true) := by
  unfold Lock Head
  decide

variable {ι : Type*}

/-- Any occurrence of a bit in the external graph reaches a terminal of that bit.
The two rankings can be unrelated. -/
theorem escape (word : ι → Bool) (A B : ι) (bit : Bool)
    (rank : ι → ℕ) (left right : ι → ι)
    (edges : ∀ i, i ≠ A → i ≠ B →
      Head (word i) bit (word (left i)) (word (right i)) ∧
      rank (left i) < rank i ∧ rank (right i) < rank i)
    (i : ι) (hi : word i = bit) : word A = bit ∨ word B = bit := by
  suffices h : ∀ n : ℕ, ∀ j, rank j = n → word j = bit →
      word A = bit ∨ word B = bit from h (rank i) i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj hv
    by_cases ha : j = A
    · exact Or.inl (ha ▸ hv)
    by_cases hb : j = B
    · exact Or.inr (hb ▸ hv)
    obtain ⟨row, hl, hr⟩ := edges j ha hb
    rcases row hv with h | h
    · exact ih _ (hj ▸ hl) _ rfl h
    · exact ih _ (hj ▸ hr) _ rfl h

/-- The three hidden vertices occur only inside the lock. The other vertices
include A,B, both first rails C,D, and all external positions. -/
theorem orientation (word : ι → Bool) (A B C D : ι) (x y z : Bool)
    (rows : Lock (word A) (word B) x y z (word C) (word D))
    (rank : Bool → ι → ℕ) (left right : Bool → ι → ι)
    (edges : ∀ bit i, i ≠ A → i ≠ B →
      Head (word i) bit (word (left bit i)) (word (right bit i)) ∧
      rank bit (left bit i) < rank bit i ∧ rank bit (right bit i) < rank bit i) :
    ((∀ i, word i = word A) ∧ x = word A ∧ y = word A ∧ z = word A) ∨
    (word A = true ∧ word B = false ∧ word C = true ∧ word D = false) := by
  obtain ⟨casesAB, same⟩ := table _ _ _ _ _ _ _ rows
  rcases casesAB with eq | active
  · left
    have constant : ∀ i, word i = word A := by
      intro i
      rcases escape word A B (word i) (rank _) (left _) (right _)
        (edges _) i rfl with h | h
      · exact h.symm
      · exact (eq.trans h).symm
    obtain ⟨_, _, hx, hy, hz⟩ := same ((constant C).trans (constant D).symm)
    exact ⟨constant, hx.trans (constant C), hy.trans (constant C), hz.trans (constant C)⟩
  · exact Or.inr active

/-- The last two values are the entrances of the clause and variable paths. -/
theorem rails (r s : ℕ → Bool) (k : ℕ) (init : r 0 = true ∧ s 0 = false)
    (pos : ∀ i, i < k → Head (r i) true (s i) (r (i+1)))
    (neg : ∀ i, i < k → Head (s i) false (r i) (s (i+1))) :
    ∀ j, j ≤ k → r j = true ∧ s j = false := by
  intro j
  induction j with
  | zero => exact fun _ => init
  | succ j ih =>
    intro h
    obtain ⟨hr,hs⟩ := ih (by omega)
    exact ⟨(pos j h hr).resolve_left (by simp [hs]),
           (neg j h hs).resolve_left (by simp [hr])⟩

/-- An occupied literal position has the truth of its sign in the assignment
read from the positive arm. Each arm of value zero forces its whole chain. -/
theorem signal : ∀ left right positive occupied : Bool,
    (left = false ∨ right = false) →
    (positive = true → left = false → occupied = false) →
    (positive = false → right = false → occupied = false) →
    occupied = true → left = positive := by
  decide

#print axioms table
#print axioms four
#print axioms escape
#print axioms orientation
#print axioms rails
#print axioms signal
end SixRegularPrism
