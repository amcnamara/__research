import PhysicalPnp.ClauseParityFixedInput
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt

/-! A shared anchor register for width-three SAT. Site counts charge binary
records. Distinct terms may read the same anchor, at unrestricted distance. -/

namespace PhysicalPnp.PairShareBoard

private theorem linear_fit (n : ℕ) : n ≤ (n+1).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private theorem enough (n : ℕ) : ∃ k : ℕ, n ≤ k*(k-1)/2 :=
  ⟨n+1, by simpa only [Nat.choose_two_right] using linear_fit n⟩

/-- Search increasing register sizes, testing the integer triangular number. -/
def anchors (n : ℕ) : ℕ := Nat.find (enough n)

theorem fits (n : ℕ) : n ≤ (anchors n).choose 2 := by
  rw [Nat.choose_two_right]
  exact Nat.find_spec (enough n)

theorem least (n k : ℕ) : anchors n ≤ k ↔ n ≤ k.choose 2 := by
  constructor
  · intro h
    exact (fits n).trans (Nat.choose_le_choose 2 h)
  · intro h
    exact Nat.find_min' (enough n) (by simpa only [Nat.choose_two_right] using h)

theorem anchors_linear (n : ℕ) : anchors n ≤ n+1 := (least ..).mpr (linear_fit n)

theorem anchors_sqrt (n : ℕ) : anchors n ≤ (2*n).sqrt+2 := by
  apply (least ..).mpr
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have h := Nat.lt_succ_sqrt (2*n)
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at *
  have sub : (2*n).sqrt+2-1=(2*n).sqrt+1 := by omega
  rw [sub]
  nlinarith

theorem anchors_hundred : anchors 100=15 := by
  have lo := (least 100 14).not.mpr (by decide)
  have hi := (least 100 15).mpr (by decide)
  omega

end PhysicalPnp.PairShareBoard
