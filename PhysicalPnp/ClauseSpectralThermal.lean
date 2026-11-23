import PhysicalPnp.ClauseSpectralCount
import Mathlib.Algebra.Polynomial.Derivative

/-! Recover the public moments by differentiating the partition polynomial
with respect to log fugacity on the canonical assignment sector, including conditioned sectors.
Its constant term counts the ground assignments. -/

namespace PhysicalPnp.ClauseSpectralThermal

open LocalReferenceSpin (Formula)
open EqualityChainCut (violations)
open ClauseViolationMoments (Pins Extends)
open Polynomial
open scoped Polynomial

noncomputable def weighted (F : Formula n) (pins : Pins n) (k : ℕ) : ℚ[X] :=
  ∑ x : Fin n → Bool, if Extends pins x then
    C ((violations F x : ℚ)^k) * X^(violations F x) else 0

noncomputable def partition (F : Formula n) (pins : Pins n) : ℚ[X] := weighted F pins 0

noncomputable def euler (p : ℚ[X]) := X * derivative p

private theorem monomial_step (u k : ℕ) :
    euler (C ((u:ℚ)^k) * X^u) = C ((u:ℚ)^(k+1)) * X^u := by
  cases u with
  | zero => cases k <;> simp [euler]
  | succ u =>
    rw [euler,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow_succ,
      pow_succ (↑(u+1):ℚ),map_mul,pow_succ X u]
    simp only [Nat.cast_succ]
    ring

theorem next (F : Formula n) (pins : Pins n) (k : ℕ) :
    euler (weighted F pins k) = weighted F pins (k+1) := by
  rw [euler,weighted,derivative_sum,Finset.mul_sum,weighted]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Extends pins x
  · simpa only [if_pos h] using monomial_step (violations F x) k
  · simp [h]

theorem orders (F : Formula n) (pins : Pins n) (k : ℕ) :
    euler^[k] (partition F pins) = weighted F pins k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,next]

/-- The k-th power moment is read at unit fugacity (uniform assignments). -/
theorem read (F : Formula n) (pins : Pins n) (k : ℕ) :
    (euler^[k] (partition F pins)).eval 1 = ClauseSpectralSearch.raw F pins k := by
  rw [orders,weighted,eval_finset_sum,ClauseSpectralSearch.raw,ClauseViolationMoments.moment_eq,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Extends pins x <;> simp [h]

theorem ground (F : Formula n) :
    (partition F []).eval 0 = (ClauseSpectralCompleteness.modelCount F : ℚ) := by
  rw [partition,weighted,eval_finset_sum]
  simp only [Extends,List.not_mem_nil,IsEmpty.forall_iff,implies_true,if_true,pow_zero,map_one,one_mul,
    eval_pow,eval_X,zero_pow_eq,EqualityChainCut.zero_violations]
  rw [←Finset.sum_filter]
  simp [ClauseSpectralCompleteness.modelCount]

end PhysicalPnp.ClauseSpectralThermal
