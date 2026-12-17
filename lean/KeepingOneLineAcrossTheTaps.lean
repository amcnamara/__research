import Mathlib.Tactic

namespace KeepingOneLineAcrossTheTaps
open Finset
variable {M E S : Type} [Fintype E] [DecidableEq E] [DecidableEq S]

/-- Pick an edge of one bundle avoiding the errors for all close
masks, including masks whose nearest shores differ. -/
theorem chooseEdge (near : Finset M) (edgeSet : M → Finset E)
    (d : ℕ) (size : ∀ j ∈ near, (edgeSet j).card ≤ d)
    (room : near.card * d < Fintype.card E) :
    ∃ e : E, ∀ j ∈ near, e ∉ edgeSet j := by
  by_contra! h
  have incl : (univ : Finset E) ⊆ near.biUnion edgeSet := by
    intro e _
    exact mem_biUnion.mpr (h e)
  have a := card_le_card incl
  rw [card_univ] at a
  have b : (near.biUnion edgeSet).card ≤ near.card * d := by
    refine (card_biUnion_le).trans ?_
    simpa using (sum_le_sum size)
  exact (Nat.not_le_of_gt room) (a.trans b)

/-- An incidence vector measured on these same representatives is
linear on all tap combinations, and correct on the close ones. -/
theorem lines (E V M : Type) [AddCommGroup M]
    (read : M → E → ZMod 2) (reps : V → E)
    (add : ∀ x y e, read (x+y) e = read x e + read y e)
    (target : M → V → ZMod 2) (near : Set M)
    (exactAt : ∀ j ∈ near, ∀ v, read j (reps v) = target j v) :
    ∃ f : M → V → ZMod 2, (∀ j ∈ near, f j = target j) ∧
      (∀ x y, f (x+y) = f x + f y) := by
  refine ⟨fun j v => read j (reps v), fun j hj => ?_, fun x y => ?_⟩
  · exact funext (exactAt j hj)
  exact funext (fun v => add x y (reps v))

/-- The difference from the single representative term is small
even if the retained term itself is small. -/
theorem tail (cuts : Finset S) (sgn term : S → ℝ)
    (r : S) (hr : r ∈ cuts) (δ : ℝ) (d : 0 ≤ δ)
    (unit : ∀ j ∈ cuts, |sgn j| = 1)
    (small : ∀ j ∈ cuts, j ≠ r → |term j| ≤ δ) :
    |(∑ j ∈ cuts, sgn j * term j) - sgn r * term r| ≤ cuts.card * δ := by
  rw [← sum_erase_add _ _ hr, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ cuts.erase r, δ := by
      refine sum_le_sum (fun j hj => ?_)
      obtain ⟨hj', hmem⟩ := mem_erase.mp hj
      rw [abs_mul, unit j hmem, one_mul]
      exact small j hmem hj'
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (erase_subset r cuts)) d

/-- Separation at the genuine column gives an upper bound of one on
the claimed beta. The sign test on the scaled row gives the contradiction. -/
theorem margin (p a loss b β : ℝ) (s : 0 < p)
    (gap : b < β) (hi : β ≤ 1) (floor : 0 ≤ b)
    (row : β * a ≤ p) (small : loss < p * (β - b)) :
    b * a + loss < p := by
  have t : 0 < β := floor.trans_lt gap
  have h : β * loss < p * (β - b) := by
    calc
      _ < β * (p * (β - b)) := mul_lt_mul_of_pos_left small t
      _ ≤ _ := mul_le_of_le_one_left (mul_pos s (sub_pos.mpr gap)).le hi
  apply lt_of_mul_lt_mul_left _ t.le
  nlinarith [mul_le_mul_of_nonneg_left row floor]

#print axioms chooseEdge
#print axioms lines
#print axioms tail
#print axioms margin
end KeepingOneLineAcrossTheTaps
