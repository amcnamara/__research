import Mathlib.Combinatorics.Pigeonhole

/-! A monitor gets the full transition names, including every scanned symbol.
Its state also labels the counted occurrences. A repeated state at three
ordered boundaries permits a nontrivial exchange of adjacent loops. -/

namespace FrozenReplay

variable {Q A : Type}

theorem threeBoundaries [Fintype Q] {n : ℕ} (mark : Fin n → Q)
    (many : Fintype.card Q * 2 < n) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ mark i = mark j ∧ mark j = mark k := by
  classical
  obtain ⟨q,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card mark
    (n := 2) (by simpa using many)
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  have order : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨
      (j < i ∧ i < k) ∨ (j < k ∧ k < i) ∨
      (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases order with h|h|h|h|h|h
  · exact ⟨i,j,k,h.1,h.2,hi.trans hj.symm,hj.trans hk.symm⟩
  · exact ⟨i,k,j,h.1,h.2,hi.trans hk.symm,hk.trans hj.symm⟩
  · exact ⟨j,i,k,h.1,h.2,hj.trans hi.symm,hi.trans hk.symm⟩
  · exact ⟨j,k,i,h.1,h.2,hj.trans hk.symm,hk.trans hi.symm⟩
  · exact ⟨k,i,j,h.1,h.2,hk.trans hi.symm,hi.trans hj.symm⟩
  · exact ⟨k,j,i,h.1,h.2,hk.trans hj.symm,hj.trans hi.symm⟩

variable (step : Q → A → Q)

def paid (pay : Q → A → ℕ) (q : Q) : List A → ℕ
  | [] => 0
  | a::w => pay q a + paid pay (step q a) w

theorem splitCost (pay : Q → A → ℕ) (q : Q) (u v : List A) :
    paid step pay q (u ++ v) =
      paid step pay q u + paid step pay (u.foldl step q) v := by
  induction u generalizing q with
  | nil => simp [paid]
  | cons a u ih => simp only [List.cons_append, paid, List.foldl_cons, ih, Nat.add_assoc]

theorem interchange (q : Q) (p u v z : List A) (q₀ : Q)
    (start : p.foldl step q = q₀)
    (loop₁ : u.foldl step q₀ = q₀) (loop₂ : v.foldl step q₀ = q₀) :
    (p ++ u ++ v ++ z).foldl step q = (p ++ v ++ u ++ z).foldl step q ∧
    ∀ pay : Q → A → ℕ, paid step pay q (p ++ u ++ v ++ z) =
                         paid step pay q (p ++ v ++ u ++ z) := by
  constructor
  · simp only [List.foldl_append, start, loop₁, loop₂]
  · intro pay
    simp only [splitCost, List.foldl_append, start, loop₁, loop₂]
    omega

theorem changed (a b : A) (hne : a ≠ b) (u v : List A) :
    (a::u) ++ (b::v) ≠ (b::v) ++ (a::u) := by simp [hne]

#print axioms threeBoundaries
#print axioms interchange
#print axioms changed
end FrozenReplay
