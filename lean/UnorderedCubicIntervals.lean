import Std.Tactic

/-! The final scalar argument is indexed by binary masks. Keep the
    additive evaluation abstract, so it may return packed affine values. -/
namespace UnorderedCubicIntervals

def total : List Nat → Nat
  | [] => 0
  | x :: l => x ^^^ total l

theorem reorder {l r : List Nat} (p : l.Perm r) : total l = total r := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l =>
    simp only [total]
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_comm y x]
  | trans _ _ ih ij => exact Eq.trans ih ij

theorem additive (f : Nat → Nat) (mapXor : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (items : List Nat) : total (items.map f) = f (total items) := by
  induction items with
  | nil =>
    have hz := mapXor 0 0
    simp at hz
    exact Eq.symm hz
  | cons x l ih => simp only [List.map_cons, total, ih, mapXor]

theorem missing (x : Nat) (rest observed : List Nat)
    (p : observed.Perm rest) (zero : total (x :: rest) = 0) : x = total observed := by
  rw [reorder p]
  change x ^^^ total rest = 0 at zero
  calc
    x = (x ^^^ total rest) ^^^ total rest := by simp [Nat.xor_assoc]
    _ = total rest := by rw [zero, Nat.zero_xor]

theorem paired (i : Nat) : (2*i) ^^^ (2*i+1) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero => simp [Nat.testBit_xor, Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2*i+1)/2 = 2*i/2 by omega]
    simp

theorem next (n : Nat) : total (List.range (n+1)) = n ^^^ total (List.range n) := by
  rw [List.range_succ]
  exact reorder List.perm_append_comm

theorem four (n : Nat) : total (List.range (4*n)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4*n.succ = 4*n+1+1+1+1 by omega, next, next, next, next, ih]
    have h (k : Nat) : (2*k+1) ^^^ (2*k) = 1 := by
      rw [Nat.xor_comm, paired]
    have h1 : (4*n+1) ^^^ (4*n) = 1 := by
      rw [show 4*n = 2*(2*n) by omega, h]
    have h2 : (4*n+1+1+1) ^^^ (4*n+1+1) = 1 := by
      rw [show 4*n+1+1 = 2*(2*n+1) by omega, h]
    rw [Nat.xor_zero, h1, ← Nat.xor_assoc, h2, Nat.xor_self]

theorem unit (j : Nat) (hj : 2 ≤ j) :
    total (List.range (2^j+1)) = 2^j := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj
  rw [next, hi, Nat.pow_add]
  change 4 * 2^i ^^^ total (List.range (4 * 2^i)) = 4 * 2^i
  rw [four, Nat.xor_zero]

/-- Equality of the nontrivial prefix observations forces equality on
    every binary basis vector. The first three masks are 1, 4 and 7. -/
theorem recover (f g : Nat → Nat) (m : Nat)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (obs : ∀ n, (n = 2 ∨ n = 5 ∨ n = 7 ∨ ∃ j, 3 ≤ j ∧ j < m ∧ n = 2^j+1) →
        total ((List.range n).map f) = total ((List.range n).map g)) :
    ∀ i, i < m → f (2^i) = g (2^i) := by
  simp only [additive f hf, additive g hg] at obs
  have a : f 1 = g 1 := obs 2 (by simp)
  have b : f 4 = g 4 := obs 5 (by simp)
  have c : f 7 = g 7 := obs 7 (by simp)
  intro i hi
  match i with
  | 0 => exact a
  | 1 =>
    change f (1 ^^^ 4 ^^^ 7) = g (1 ^^^ 4 ^^^ 7)
    rw [hf, hf, hg, hg, a, b, c]
  | 2 => exact b
  | j+3 =>
    have u := obs (2^(j+3)+1) (Or.inr (Or.inr (Or.inr ⟨j+3, by omega, hi, rfl⟩)))
    rwa [unit (j+3) (by omega)] at u

#print axioms reorder
#print axioms additive
#print axioms missing
#print axioms four
#print axioms unit
#print axioms recover

end UnorderedCubicIntervals
