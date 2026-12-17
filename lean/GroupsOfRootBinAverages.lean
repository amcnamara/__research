import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GroupsOfRootBinAverages
open Finset

/-- An empirical excess survives on at least half the parts whenever
the average squared displacement from the mean is sufficiently small. -/
theorem manyGroups (I : Type*) [Fintype I] [DecidableEq I] (v : I → ℝ)
    (μ ε : ℝ) (he : 0 < ε)
    (h : 2 * ∑ i, (v i - μ)^2 < (Fintype.card I : ℝ) * ε^2) :
    2 * ((univ.filter fun i => μ - ε ≤ v i).card : ℝ) > Fintype.card I := by
  classical
  let S := univ.filter fun i => v i < μ - ε
  have l : ∀ i ∈ S, ε^2 ≤ (v i - μ)^2 := by
    intro i hi
    have eq : v i < μ - ε := (mem_filter.mp hi).2
    nlinarith only [mul_nonneg (show 0 ≤ μ-v i-ε by linarith)
      (show 0 ≤ μ-v i+ε by linarith)]
  have low := sum_le_sum l
  rw [sum_const, nsmul_eq_mul] at low
  have all : ∑ i ∈ S, (v i - μ)^2 ≤ ∑ i, (v i - μ)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  have bound : 2 * (S.card : ℝ) < Fintype.card I := by
    by_contra! bad
    linarith only [h,all,low,mul_le_mul_of_nonneg_right bad (sq_nonneg ε)]
  have both : ((univ.filter fun i => μ - ε ≤ v i).card : ℝ) + S.card = Fintype.card I := by
    have eq := sum_filter_add_sum_filter_not (univ : Finset I) (fun i => μ - ε ≤ v i)
      (fun _ => (1:ℝ))
    simpa only [S,not_le,sum_const,card_univ,nsmul_eq_mul,mul_one] using eq
  linarith

/-- A sequence of expected absolute random walk sums has decreasing
increments. Equal occupancy bounds any distribution of loads. -/
theorem supportingLine (v : ℕ → ℝ)
    (dec : ∀ i j, i ≤ j → v (j+1)-v j ≤ v (i+1)-v i)
    (n d : ℕ) :
    v n ≤ v d + ((n:ℝ) - d) * (v (d+1)-v d) := by
  rcases Nat.le_total d n with hn|hn
  · induction n, hn using Nat.le_induction with
    | base => simp
    | succ j hj h =>
       rw [Nat.cast_succ]
       linarith only [h,dec d j hj]
  · induction hn using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi h =>
       rw [Nat.cast_succ] at h
       linarith only [h,dec i d (Nat.le_of_succ_le hi)]

theorem equalLoads (I : Type*) [Fintype I] (loads : I → ℕ)
    (d : ℕ) (h : ∑ i, loads i = Fintype.card I * d)
    (v : ℕ → ℝ) (dec : ∀ i j, i ≤ j → v (j+1)-v j ≤ v (i+1)-v i) :
    ∑ i, v (loads i) ≤ Fintype.card I * v d := by
  have b := sum_le_sum (s := univ) fun i _ => supportingLine v dec (loads i) d
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,←Nat.cast_sum,h,Nat.cast_mul,sub_self,zero_mul,add_zero] at b
  exact b

theorem step (a b : ℝ) (n : ℕ)
    (rec : 2*((n:ℝ)+1)*b = (2*n+1)*a) :
    ((n:ℝ)+1)*b - n*a = a/2 := by
  linarith only [rec]

/-- Scaling a hit indicator of probability p to the limiting rate e
and matching it to a tilted draw. The squared error from the scaling
part has no mean drift after the distribution change. -/
theorem tilt (p e z : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e) (hp' : p ≤ 1) (he' : e ≤ 1)
   (hz : |z| ≤ 1) : ((p-e)*z)^2 ≤ |p-e| := by
  rw [← sq_abs,abs_mul]
  have c := abs_nonneg (p-e)
  have b : |p-e| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have d : |p-e| * |z| ≤ |p-e| := by nlinarith only [mul_le_mul_of_nonneg_left hz c]
  nlinarith only [mul_nonneg c (abs_nonneg z),b,d]

#print axioms manyGroups
#print axioms supportingLine
#print axioms equalLoads
#print axioms step
#print axioms tilt
end GroupsOfRootBinAverages
