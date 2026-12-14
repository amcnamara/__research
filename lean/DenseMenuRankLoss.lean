import Std.Tactic

/- The cut count is on projected incidence columns, the loss on the original
   marked vectors. A nonempty set of t slots has lost rank r > t. -/
namespace DenseMenuRankLoss

theorem pay {s t r h a b : Nat}
    (loss : r ≤ s + h) (excess : t < r)
    (cut : b * (s + 1) + a * t ≤ b * t) :
    a * t + 2 * b ≤ b * h := by
  have step := Nat.mul_le_mul_left b (show t + 1 ≤ s + h by omega)
  simp only [Nat.mul_add, Nat.mul_one] at step cut
  omega

theorem two_marks {s t r : Nat}
    (nonempty : 0 < t) (loss : r ≤ s + 2) (excess : t < r)
    (cut : 0 < s → 7 * (s + 1) ≤ 6 * t) :
    t = 1 ∧ s = 0 ∧ r = 2 := by
  by_cases h : 0 < s
  · have := cut h
    omega
  · omega

theorem all_slots {s t r h : Nat}
    (nonempty : 0 < t) (loss : r ≤ s + h) (excess : t < r)
    (cut : 0 < s → 7 * (s + 1) ≤ 6 * t) :
    t < 7 * h ∧ r < 8 * h := by
  by_cases hs : 0 < s
  · have := cut hs
    omega
  · omega

-- U is independent with neighbors S. A perfect matching spends one
-- vertex of S per vertex of U and two per edge internal to S.
theorem one_crossing {u s inner crossing : Nat}
    (size : s = u + 1) (count : s = u + 2 * inner + crossing) :
    crossing = 1 ∧ inner = 0 := by
  omega

#print axioms pay
#print axioms two_marks
#print axioms all_slots
#print axioms one_crossing
end DenseMenuRankLoss
