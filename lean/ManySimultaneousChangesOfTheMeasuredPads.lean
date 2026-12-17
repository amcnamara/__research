import Mathlib

namespace ManySimultaneousChangesOfTheMeasuredPads
open Finset

section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- With the later coordinates fixed, p(x,y) is the mass over the earlier
coordinates of points labelled y at the current coordinate x.  c(y) is the
mass of earlier coordinates at which y is possible for SOME value of x.
A line has at most q different labels.  Density is not conditioned on success. -/
theorem axis (p : X → Y → ℝ) (c : Y → ℝ) (q : ℝ)
    (hc : ∀ y, 0 ≤ c y ∧ c y ≤ 1)
    (hp : ∀ x y, 0 ≤ p x y ∧ p x y ≤ c y)
    (budget : ∑ y, c y ≤ q) :
    (∑ x, ∑ y, (p x y)^2)^2 ≤ q * (∑ y, (∑ x, p x y)^2) := by
  have h : (∑ x, ∑ y, (p x y)^2) ≤ ∑ y, c y * ∑ x, p x y := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hp x y).2 (hp x y).1
  have h' : ∑ y, (c y)^2 ≤ q := by
    refine le_trans (sum_le_sum fun y _ => ?_) budget
    simpa [sq] using mul_le_mul_of_nonneg_left (hc y).2 (hc y).1
  calc
    _ ≤ (∑ y, c y * ∑ x, p x y)^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ ≤ _ := (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right h' (by positivity))

/-- No independence between the coordinates is needed after restricting
to a dense event. Start with the uniform axis measures on the whole cube. -/
theorem iterate (u : ℕ → ℝ) (q : ℝ) (k : ℕ)
    (hq : 1 ≤ q) (hu : ∀ i, 0 ≤ u i)
    (step : ∀ i < k, (u i)^2 ≤ q * u (i+1)) :
    (u 0)^(2^k) ≤ q^(2^k-1) * u k := by
  have hn : 0 ≤ q := by linarith
  induction k with
  | zero => simp
  | succ j ih =>
      have e : 2*(2^j-1)+1 = 2^(j+1)-1 := by
        have t : 0 < 2^j := by positivity
        rw [pow_succ]
        omega
      calc
        _ = ((u 0)^(2^j))^2 := by rw [pow_succ, pow_mul]
        _ ≤ (q^(2^j-1) * u j)^2 :=
          pow_le_pow_left₀ (by have := hu 0; positivity)
            (ih (fun i h => step i (by omega))) 2
        _ = q^(2*(2^j-1)) * (u j)^2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2]
        _ ≤ q^(2*(2^j-1)) * (q * u (j+1)) :=
          mul_le_mul_of_nonneg_left (step j (by omega)) (by positivity)
        _ = _ := by rw [← mul_assoc, ← pow_succ, e]

theorem heavy (p : Y → ℝ) (m : ℝ)
    (hp : ∀ y, 0 ≤ p y ∧ p y ≤ m)
    (hs : ∑ y, p y ≤ 1) : ∑ y, (p y)^2 ≤ m * ∑ y, p y ∧
      (0 ≤ m → ∑ y, (p y)^2 ≤ m) := by
  have h : ∑ y, (p y)^2 ≤ m * ∑ y, p y := by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hp y).2 (hp y).1
  exact ⟨h, fun hm => h.trans (by simpa using mul_le_mul_of_nonneg_left hs hm)⟩
end

#print axioms axis
#print axioms iterate
#print axioms heavy
end ManySimultaneousChangesOfTheMeasuredPads
