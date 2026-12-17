import Mathlib

namespace ConditioningOutSelectedFlipsInThePair
open Finset

/-- Inclusion-exclusion through a terms on a mask with t selected hits. -/
def detector (a t : ℕ) : ℝ :=
  ∑ i ∈ range (a+1), (-1:ℝ)^i * (t.choose i : ℝ)

lemma step (a t : ℕ) :
    detector (a+1) t = detector a t + (-1:ℝ)^(a+1) * (t.choose (a+1) : ℝ) :=
  sum_range_succ _ _

theorem zero (a : ℕ) : detector a 0 = 1 := by
  induction a with
  | zero => simp [detector]
  | succ a ih => simp [step, ih]

theorem nonzero (a j : ℕ) :
    detector a (j+1) = (-1:ℝ)^a * (j.choose a : ℝ) := by
  induction a with
  | zero => simp [detector]
  | succ a ih =>
    rw [step, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

theorem tail (a j : ℕ) :
    (detector a (j+1))^2 ≤ (if j < a then 0 else (4:ℝ)^j) := by
  rw [nonzero, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  split_ifs with h
  · simp [Nat.choose_eq_zero_of_lt h]
  · have le : (j.choose a : ℝ) ≤ 2^j := by
      cases j with
      | zero => cases a <;> simp
      | succ j =>
        have h' := Nat.choose_succ_le_two_pow j a
        exact_mod_cast h'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))
    calc
      _ ≤ ((2:ℝ)^j)^2 := pow_le_pow_left₀ (by positivity) le _
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- Bounded signed weight. A tail cannot be dropped just because a
conditioning event happened to have zero signed mass. -/
theorem tailCharge {X : Type} [Fintype X] (p w f g : X → ℝ)
    (b t : ℝ) (hb : 0 ≤ b)
    (prob : ∀ x, 0 ≤ p x) (weight : ∀ x, |w x| ≤ b)
    (loss : ∑ x, p x * |f x - g x| ≤ t) :
    |(∑ x, p x*w x*f x) - ∑ x, p x*w x*g x| ≤ b*t := by
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss hb)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (prob x)]
  calc
    _ ≤ p x * b * |f x - g x| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight x) (prob x))
        (abs_nonneg _)
    _ = _ := by ring

/-- Tensor the entire data matrix with all post-noise characters before
factoring it. A finite weighted contraction restores the detector square. -/
theorem tensorSquare {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (p q : J → ℝ) (a : I → ℝ) (h : J → I → ℝ) (g : I → K → ℝ)
    (gram : ∀ i i', ∑ j, p j * q j * (h j i * h j i') =
                     ∑ k, g i k * g i' k) :
    ∑ j, p j * q j * (∑ i, a i * h j i)^2 =
      ∑ k, (∑ i, a i * g i k)^2 := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (s := (univ : Finset K))]
  refine sum_congr rfl fun i' _ => ?_
  calc
    _ = a i * a i' * ∑ j, p j * q j * (h j i * h j i') := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [gram, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring

#print axioms zero
#print axioms nonzero
#print axioms tail
#print axioms tailCharge
#print axioms tensorSquare
end ConditioningOutSelectedFlipsInThePair
