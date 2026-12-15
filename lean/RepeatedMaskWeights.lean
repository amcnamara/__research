import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace RepeatedMaskWeights

/-- k! orders of the same sampled residual addresses. The binomial
arm and the uniform assignment amplitudes cancel their multiplicity. -/
theorem placement (t k : ℕ) (h : k ≤ t) (a : ℝ) :
    (k.factorial : ℝ) * t.choose k * a / t.descFactorial k = a := by
  have hp : (t.descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun e => not_lt_of_ge h (Nat.descFactorial_eq_zero_iff_lt.mp e))
  rw [div_eq_iff hp, mul_comm a]
  congr 1
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Two stages of drawing distinct addresses have the same total
acceptance at every residual count. -/
theorem survival (n t k : ℕ) (h : k ≤ t) (r : ℝ) :
    (n.descFactorial k : ℝ) * r^k *
    ((n-k).descFactorial (t-k) * r^(t-k)) =
    (n.descFactorial t : ℝ) * r^t := by
  have e := Nat.descFactorial_mul_descFactorial (n := n) h
  have f : r^k * r^(t-k) = r^t := by rw [← pow_add, Nat.add_sub_of_le h]
  conv => rhs; rw [← e, Nat.cast_mul, ← f]
  ring

/-- On a dead seed, toggling a violated row pairs all choices of
the random row combination with opposite scores. -/
theorem dead {ι : Type*} [Fintype ι] (score : ι → ℝ)
    (flip : ι → ι) (neg : ∀ i, score (flip i) = - score i)
    (ne : ∀ i, flip i ≠ i) (inv : ∀ i, flip (flip i) = i) :
    ∑ i, score i = 0 :=
  Finset.sum_ninvolution flip (fun i => by rw [neg, add_neg_cancel])
    (fun i _ => ne i) (fun i => Finset.mem_univ _) inv

/-- The common same-mask diagonal cancels from the two-seed-law test. -/
theorem gap (r d g e : ℝ) :
    (r*d+(1-r)*g^2) - (r*d+(1-r)*(e*g)^2) =
    (1-r)*g^2*(1-e^2) := by ring

#print axioms placement
#print axioms survival
#print axioms dead
#print axioms gap
end RepeatedMaskWeights
