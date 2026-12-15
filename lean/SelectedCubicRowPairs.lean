import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional Gram estimate for a retained classical distribution. -/
namespace SelectedCubicRowPairs
open Finset
variable {A U V : Type*} [Fintype A] [Fintype U] [Fintype V]

/-- A weighted sign system with absolute row sums of its Gram matrix at most B. -/
theorem schur (w : A → ℝ) (z : A → V → ℝ) (B : ℝ)
    (row : ∀ i, ∑ j, |∑ a, w a * z a i * z a j| ≤ B) (x : V → ℝ) :
    ∑ a, w a * (∑ i, x i * z a i)^2 ≤ B * ∑ i, (x i)^2 := by
  let k (i j : V) := ∑ a, w a * z a i * z a j
  have sym : ∀ i j, k i j = k j i := by
    intro i j
    exact sum_congr rfl fun a _ => by ring
  have front : ∑ i, ∑ j, (x i)^2 * |k i j| ≤ B * ∑ i, (x i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have rear : ∑ i, ∑ j, (x j)^2 * |k i j| ≤ B * ∑ i, (x i)^2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) front
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym]
  calc
    _ = ∑ i, ∑ j, x i * x j * k i j := by
      unfold k
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring
    _ ≤ ∑ i, ∑ j, ((x i)^2 * |k i j| + (x j)^2 * |k i j|) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases le_total 0 (k i j) with h | h
      · rw [abs_of_nonneg h]
        nlinarith [mul_nonneg h (sq_nonneg (x i - x j))]
      · rw [abs_of_nonpos h]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i + x j))]
    _ ≤ _ := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul]
      linarith

/-- A column can have zero probability. Only the true joint atom is capped. -/
theorem column (c : U → ℝ) (v L : ℝ) (hv : 0 ≤ v)
    (hc : ∀ i, 0 ≤ c i) (mass : ∑ i, c i ≤ 1) (hL : 0 ≤ L)
    (cap : ∀ i, v * c i ≤ L) :
    ∑ i, ∑ j, (v * c i * c j)^2 ≤ L^2 := by
  have top : ∑ i, v * c i * c i ≤ L := by
    calc
      _ ≤ ∑ i, L * c i := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (cap i) (hc i)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right hL mass
  have low : 0 ≤ ∑ i, v * c i * c i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg hv (hc i)) (hc i)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ low top 2)
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem across (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (x : A → U → U → ℝ) :
    (∑ a, w a * ∑ i, ∑ j, x a i j)^2 ≤
    (Fintype.card U : ℝ)^2 * ∑ i, ∑ j, ∑ a, w a * (x a i j)^2 := by
  let y : A × U × U → ℝ := fun z => x z.1 z.2.1 z.2.2
  have cs : (∑ z : A × U × U, w z.1 * y z)^2 ≤
      (∑ z : A × U × U, w z.1) * ∑ z : A × U × U, w z.1 * (y z)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul _
      (fun z _ => hw z.1) (fun z _ => mul_nonneg (hw z.1) (sq_nonneg _))
      (fun z _ => by ring)
  simp only [Fintype.sum_prod_type, y] at cs
  have count : (∑ a : A, ∑ _i : U, ∑ _j : U, w a) = (Fintype.card U : ℝ)^2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hw1]
    ring
  rw [count] at cs
  conv_lhs => simp only [mul_sum]
  refine cs.trans (le_of_eq ?_)
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem offDiagonal (w : A → ℝ) (ν : V → ℝ) (c : U → V → ℝ)
    (z : A → U → V → ℝ) (off : U → U → Prop) [DecidableRel off]
    (B L : ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hν : ∀ v, 0 ≤ ν v) (hc : ∀ i v, 0 ≤ c i v)
    (mass : ∀ v, ∑ i, c i v ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (cap : ∀ i v, ν v * c i v ≤ L)
    (row : ∀ i j, off i j → ∀ v, ∑ t,
      |∑ a, w a * (z a i v * z a j v) * (z a i t * z a j t)| ≤ B) :
    (∑ a, w a * ∑ i, ∑ j, if off i j then
      |∑ v, ν v * c i v * c j v * (z a i v * z a j v)| else 0)^2 ≤
      (Fintype.card U : ℝ)^2 * B * Fintype.card V * L^2 := by
  let f (a : A) (i j : U) := if off i j then
      |∑ v, ν v * c i v * c j v * (z a i v * z a j v)| else 0
  have each (i j : U) : ∑ a, w a * (f a i j)^2 ≤
      B * ∑ v, (ν v * c i v * c j v)^2 := by
    by_cases h : off i j
    · simp only [f, if_pos h, sq_abs]
      exact schur w (fun a v => z a i v * z a j v) B (row i j h)
        (fun v => ν v * c i v * c j v)
    · simp only [f, if_neg h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sum_const_zero]
      exact mul_nonneg hB (sum_nonneg fun _ _ => sq_nonneg _)
  have allCols : ∑ i, ∑ j, ∑ v, (ν v * c i v * c j v)^2 ≤
      (Fintype.card V : ℝ) * L^2 := by
    calc
      _ = ∑ v, ∑ i, ∑ j, (ν v * c i v * c j v)^2 := by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _v : V, L^2 := sum_le_sum fun v _ =>
        column (fun i => c i v) (ν v) L (hν v) (fun i => hc i v) (mass v) hL
          (fun i => cap i v)
      _ = _ := by simp
  refine (across w hw hw1 f).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j) ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left allCols hB

end SelectedCubicRowPairs
#print axioms SelectedCubicRowPairs.schur
#print axioms SelectedCubicRowPairs.column
#print axioms SelectedCubicRowPairs.offDiagonal
