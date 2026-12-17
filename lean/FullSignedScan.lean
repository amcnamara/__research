import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The four functions a,b,c,d are square roots of transcript probabilities.
A conditional null includes a fresh fair choice of 00 or 01 at this site.
The receiver's sign is recorded on each transcript.
-/
namespace FullSignedScan
open Finset
variable {T : Type*} [Fintype T]

private theorem test (x y s : T → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (hs : ∀ i, s i ^ 2 = 1) :
    (∑ i, s i * (x i ^ 2 - y i ^ 2)) ^ 2 ≤ 4 * ∑ i, (x i - y i) ^ 2 := by
  have bound : ∑ i, (s i * (x i + y i)) ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2*x i ^ 2 + 2*y i ^ 2) := by
        refine sum_le_sum (fun i _ => ?_)
        rw [mul_pow, hs]
        nlinarith [sq_nonneg (x i - y i)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]; norm_num
  have iden (i : T) : s i * (x i ^ 2 - y i ^ 2) =
      s i * (x i + y i) * (x i - y i) := by ring
  simp_rw [iden]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => s i * (x i + y i))
    (fun i => x i - y i)).trans (mul_le_mul_of_nonneg_right bound
      (sum_nonneg fun i _ => sq_nonneg _))

theorem replaced (a b c d s : T → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1)
    (hs : ∀ i, s i ^ 2 = 1)
    (rect : ∀ i, a i * d i = b i * c i) :
    (∑ i, s i * (d i ^ 2 - (a i ^ 2 + b i ^ 2)/2)) ^ 2 ≤
      18 * ∑ i, ((a i - b i)^2 + (a i - c i)^2) := by
  have pasting : ∑ i, (d i - a i)^2 = ∑ i, (b i - c i)^2 := by
    have row (i : T) : (d i - a i)^2 =
        d i^2 + a i^2 - 2*(b i*c i) := by rw [← rect]; ring
    have col (i : T) : (b i - c i)^2 =
        b i^2 + c i^2 - 2*(b i*c i) := by ring
    simp_rw [row, col, sum_sub_distrib, sum_add_distrib, hd, ha, hb, hc]
  let u i := (a i - b i)^2 + (a i - c i)^2
  have h : ∑ i, (b i - c i)^2 ≤ 2 * ∑ i, u i := by
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    unfold u
    nlinarith [sq_nonneg (2*a i - b i - c i)]
  have h' : ∑ i, (a i - b i)^2 ≤ ∑ i, u i :=
    sum_le_sum (fun i _ => le_add_of_nonneg_right (sq_nonneg _))
  have p := test d a s hd ha hs
  rw [pasting] at p
  have q := test a b s ha hb hs
  have expand (i : T) : s i * (d i ^ 2 - (a i ^ 2 + b i ^ 2)/2) =
      s i * (d i ^ 2 - a i ^ 2) + s i * (a i ^ 2 - b i ^ 2)/2 := by ring
  have divided (f : T → ℝ) : ∑ i, f i / 2 = (∑ i, f i) / 2 := by
    simp_rw [div_eq_mul_inv, sum_mul]
  simp_rw [expand, sum_add_distrib, divided]
  have final (x y v : ℝ) (hx : x^2 ≤ 8*v) (hy : y^2 ≤ 4*v) :
      (x + y/2)^2 ≤ 18*v := by nlinarith [sq_nonneg (x-y/2)]
  unfold u at h h'
  rw [sum_add_distrib] at h h'
  apply final <;> linarith only [p, q, h, h']

#print axioms replaced

end FullSignedScan
