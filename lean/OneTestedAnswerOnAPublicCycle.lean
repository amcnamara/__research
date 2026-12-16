import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A successful Boolean search on every printed edge must return
some false certificate on each nontrivial cycle. Extra failures at
fixed points count separately. No independence along a cycle. -/
namespace PublicCycleTest
open Finset

theorem odd (a b c : Bool) : a = b ∨ b = c ∨ c = a := by
  cases a <;> cases b <;> cases c <;> decide

theorem cyclic_tally {I : Type*} [Fintype I] [DecidableEq I] (r : I ≃ I)
    (period : ∀ i, r (r (r i)) = i) (h : I → Bool) (failed : I → ℕ)
    (cover : ∀ i, h i = h (r i) → 1 ≤ failed i) :
    Fintype.card I + 2 * (∑ i, if r i = i then 1 else 0) ≤
      3 * ∑ i, failed i := by
  have step (i : I) :
      1 + 2 * (if r i = i then 1 else 0) ≤
      failed i + failed (r i) + failed (r (r i)) := by
    by_cases hr : r i = i
    · have hi := cover i (by rw [hr])
      simp only [hr, if_true]
      omega
    rw [if_neg hr]
    rcases odd (h i) (h (r i)) (h (r (r i))) with e|e|e
    · have := cover _ e
      omega
    · have := cover _ e
      omega
    · have := cover (r (r i)) (by rw [period, e])
      omega
  have hh := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib,
    r.sum_comp failed, r.sum_comp (fun i => failed (r i)), r.sum_comp failed] at hh
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hh
  omega

/-- For k+1 independent sampled challenges a return of density s is
kept at the first position testing that certificate successfully. -/
theorem sample (k : ℕ) (s : ℝ) (p1 : s ≤ 1) :
    (k+1:ℝ) * s ≤ (1+k*s) * (1-(1-s)^(k+1)) := by
  have hs := sub_nonneg.mpr p1
  have bern : (1+k*s)*(1-s)^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ, mul_left_comm, ← mul_assoc]
      have a : (1+((k:ℝ)+1)*s) * (1-s) ≤ 1+k*s := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg s)]
      nlinarith only [ih, mul_le_mul_of_nonneg_right a (pow_nonneg hs k)]
  rw [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right bern hs]

/-- Cauchy across all false returns, with unnormalized challenge sums. -/
theorem replay_mass {I : Type*} (B : Finset I) (k : ℕ) (s : I → ℝ)
    (p : ∀ i ∈ B, 0 < s i) (p1 : ∀ i ∈ B, s i ≤ 1) :
    (k+1:ℝ) * (B.card : ℝ)^2 ≤
     ((B.card : ℝ) + k * ∑ i ∈ B, s i) *
     ∑ i ∈ B, (1-(1-s i)^(k+1)) / s i := by
  let f := fun i => Real.sqrt (1 + k*s i)
  have prod (i) (hi : i ∈ B) : f i * f i = 1 + k*s i := by
    have := p i hi
    exact Real.mul_self_sqrt (by positivity)
  have inv (i) (hi : i ∈ B) : f i * (f i)⁻¹ = 1 := by
    have := p i hi
    unfold f
    exact mul_inv_cancel₀ (by positivity)
  have small (i) (hi : i ∈ B) :
      (k+1:ℝ) * ((f i)⁻¹)^2 ≤ (1-(1-s i)^(k+1)) / s i := by
    apply (le_div_iff₀ (p i hi)).mpr
    have h := mul_le_mul_of_nonneg_right (sample k (s i) (p1 i hi))
      (sq_nonneg ((f i)⁻¹))
    rw [← prod i hi] at h
    have he : f i * f i * ((f i)⁻¹)^2 = 1 := by
      rw [← sq, ← mul_pow, inv i hi, one_pow]
    nlinarith only [h, congrArg (· * (1-(1-s i)^(k+1))) he]
  have cs := sum_mul_sq_le_sq_mul_sq B f (fun i => (f i)⁻¹)
  rw [sum_congr rfl inv] at cs
  simp only [sq, sum_const, nsmul_eq_mul, mul_one] at cs
  have hsum : ∑ i ∈ B, f i * f i = (B.card:ℝ) + k * ∑ i ∈ B, s i := by
    rw [sum_congr rfl prod, sum_add_distrib, ← mul_sum]
    simp
  rw [hsum] at cs
  have pos : 0 ≤ (B.card:ℝ) + k * ∑ i ∈ B, s i := by
    rw [← hsum]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  rw [sq]
  refine (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ (k:ℝ)+1)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ pos
  rw [mul_sum]
  exact sum_le_sum (fun i hi => by rw [← sq]; exact small i hi)

#print axioms cyclic_tally
#print axioms sample
#print axioms replay_mass
end PublicCycleTest
