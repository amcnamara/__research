import Std.Tactic

namespace DispersedStarFlipGrowth

/-- Each first-time insertion records the number of sites already used in
the growing component, including when a step joins several older pieces. -/
def insertedOverlap (xs : List Nat) : Nat := xs.sum

theorem firstTouchCharge (xs : List Nat) (eligible : ∀ n ∈ xs, 56 ≤ n) :
    56*xs.length ≤ insertedOverlap xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := eligible x (by simp)
    have htail := ih (by intro n hn; exact eligible n (by simp [hn]))
    simp only [insertedOverlap,List.sum_cons,List.length_cons] at *
    omega

/-- The true faults and the newly inserted rows partition the touched
set. Site expansion gives fewer than 5/2 repeated incidences per row. -/
theorem originalFaultMajority (original rows : Nat) (xs : List Nat)
    (size : original+xs.length = rows) (eligible : ∀ n ∈ xs, 56 ≤ n)
    (budget : 2*insertedOverlap xs < 5*rows) :
    rows < 2*original := by
  have h := firstTouchCharge xs eligible
  omega

/-- A first crossing caused by one newly inserted row has at most
Delta adjacent old components, all smaller than the tested scale. -/
theorem crossingSize (parts : List Nat) (delta scale : Nat)
    (degree : parts.length ≤ delta)
    (small : ∀ n ∈ parts, n ≤ scale) :
    1 + parts.sum ≤ 1 + delta*scale := by
  have aux (ls : List Nat) (h : ∀ n ∈ ls, n ≤ scale) : ls.sum ≤ ls.length*scale := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (by intro n hn; exact h n (by simp [hn]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have le := Nat.le_trans (aux parts small) (Nat.mul_le_mul_right scale degree)
  omega

#print axioms originalFaultMajority
#print axioms crossingSize

end DispersedStarFlipGrowth
