import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sum a restricted squared correlation using a nonnegative majorant
for each pair. The row sum controls the loss of one, not two,
probabilities of the public request event.
-/
namespace PairedChallenges

open Finset

variable {U X : Type*} [Fintype U] [Fintype X]

theorem restrict (a : U → X → ℝ) (w : X → ℝ)
    (f : U → U → ℝ) (K : ℝ)
    (pos : ∀ u v, 0 ≤ f u v)
    (joint : ∀ u v, ∑ x, a u x * a v x ≤ f u v)
    (price : ∀ u, ∑ v, f u v ≤ K)
    (S : Finset U) :
    (∑ u ∈ S, ∑ x, w x * a u x)^2 ≤
      (∑ x, w x ^ 2) * (S.card * K) := by
  classical
  have h (u : U) : ∑ v ∈ S, ∑ x, a u x * a v x ≤ K :=
    calc
      _ ≤ ∑ v ∈ S, f u v := sum_le_sum fun v _ => joint u v
      _ ≤ ∑ v, f u v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => pos u v)
      _ ≤ K := price u
  have sq : ∑ x, (∑ u ∈ S, a u x) ^ 2 ≤ S.card * K := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ x, a u x * a v x := by
        simp_rw [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
      _ ≤ ∑ _ ∈ S, K := sum_le_sum fun u _ => h u
      _ = _ := by simp
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans <|
    mul_le_mul_of_nonneg_left sq (sum_nonneg fun _ _ => sq_nonneg _)

variable {I : Type*} [Fintype I]

theorem histories (m t p : I → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ i, 0 ≤ t i) (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i)
    (bound : ∀ i, (m i)^2 ≤ t i * (p i * K)) :
    (∑ i, m i)^2 ≤ (∑ i, t i) * ((∑ i, p i) * K) := by
  have h (i : I) : m i ≤ Real.sqrt (t i) * Real.sqrt (p i * K) := by
    rw [← Real.sqrt_mul (ht i)]
    exact Real.le_sqrt_of_sq_le (bound i)
  have step := sum_le_sum (s := univ) (fun i _ => h i)
  apply (pow_le_pow_left₀ (sum_nonneg fun i _ => hm i) step 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq
  simp_rw [Real.sq_sqrt (ht _), Real.sq_sqrt (mul_nonneg (hp _) hK)]
  rw [sum_mul (f := p)]

end PairedChallenges

#print axioms PairedChallenges.restrict
#print axioms PairedChallenges.histories
