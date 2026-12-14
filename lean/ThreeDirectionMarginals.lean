import Std

namespace ThreeDirectionMarginals

/-- The three pair equations define Boolean events at every supported
    joint atom. Values a,b,c are canonical representatives of signed sums. -/
theorem read (a b c x y z : Nat) (ha : a < 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ux : (a + b) % 15 = 2*x) (uy : (a + c) % 15 = 2*y)
    (uz : (b + c + 2*z) % 15 = 0) :
    a = x+y+z ∧ (b+y+z) % 15 = x ∧ (c+x+z) % 15 = y := by
  have e : (2*a) % 15 = (2*(x+y+z)) % 15 := by omega
  have e' : a = x+y+z := by
    have j : (a + 15 - (x+y+z)) % 15 = 0 := by omega
    omega
  omega

/-- Use a common denominator for the masses. The three sums on the
    right are unary numerators by pair overlap. -/
theorem request {T : Type} (w x y z : T → Nat) (entries : List T)
    (positive : ∀ t ∈ entries, 1 ≤ x t + y t + z t) :
    (entries.map w).sum ≤
      (entries.map fun t => w t * x t).sum +
      (entries.map fun t => w t * y t).sum +
      (entries.map fun t => w t * z t).sum := by
  induction entries with
  | nil => simp
  | cons t ts ih =>
    have hh := Nat.mul_le_mul_left (w t) (positive t (by simp))
    rw [Nat.mul_one, Nat.mul_add, Nat.mul_add] at hh
    have hr := ih (fun i h => positive i (by simp [h]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A signed difference label is an injective simultaneous reading of
    two conflicting bits. -/
theorem difference (x y : Nat) (h : x + y ≤ 1) :
    let b := (x + 15 - y) % 15
    x = (if b = 1 then 1 else 0) ∧ y = (if b = 14 then 1 else 0) := by
  dsimp
  split <;> split <;> omega

#print axioms read
#print axioms request
#print axioms difference
end ThreeDirectionMarginals
