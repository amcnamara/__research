import Std

namespace SignedMarginalParity

/-- This identity uses the *support* of each signed summand. A zero sum
    on a prohibited pair, without atomwise vanishing, is insufficient. -/
theorem signed {T : Type} (w x y z : T → Int) (b : Int) (cells : List T)
    (allowed : ∀ t ∈ cells, w t ≠ 0 → (x t + y t + z t - b) % 2 = 0) :
    ((cells.map (fun t => w t * x t)).sum +
     (cells.map (fun t => w t * y t)).sum +
     (cells.map (fun t => w t * z t)).sum -
      (cells.map w).sum * b) % 2 = 0 := by
  induction cells with
  | nil => simp
  | cons t ts ih =>
    have hi := ih (fun i h => allowed i (by simp [h]))
    have hw : (w t * (x t + y t + z t - b)) % 2 = 0 := by
      by_cases hv : w t = 0
      · simp [hv]
      · rw [Int.mul_emod, allowed t (by simp) hv]
        simp
    rw [Int.mul_sub, Int.mul_add, Int.mul_add] at hw
    simp only [List.map_cons, List.sum_cons, Int.add_mul]
    omega

theorem read {T : Type} (w x y z : T → Int) (b : Int) (cells : List T)
    (mass : (cells.map w).sum = 1)
    (allowed : ∀ t ∈ cells, w t ≠ 0 → (x t + y t + z t - b) % 2 = 0) :
    (((cells.map (fun t => w t * x t)).sum % 2 +
       (cells.map (fun t => w t * y t)).sum % 2 +
       (cells.map (fun t => w t * z t)).sum % 2) % 2) = b % 2 := by
  have h := signed w x y z b cells allowed
  rw [mass, Int.one_mul] at h
  omega

/-- With a signed correction, both auxiliary unaries forget the two
    terms at x=1. The old A support has one negative and two positive atoms. -/
theorem correction (f g h : Int → Int) :
    (f 3 + g 12 + h 0) + (f 2 + g 0 + h 1) - (f 5 + g 12 + h 1)
      = (f 2 + f 3 - f 5) + g 0 + h 0 := by omega

theorem changed (q : Nat) (hq : q = 3 ∨ q = 5) :
    (3+12) % q = 0 ∧ (2+0) % q = 2 ∧ (5+12) % q = 2 := by
  rcases hq with rfl | rfl <;> decide

#print axioms signed
#print axioms read
#print axioms correction
#print axioms changed
end SignedMarginalParity
