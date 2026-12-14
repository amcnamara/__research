import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LightCubicCut

open Finset

/-- Each distinct pair of prefix blocks is charged on at most two light totals. -/
theorem lightTrace {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (N : I → Finset V) (μ : V → ℝ) (W : I → ℝ) (σ r : ℝ)
    (pair : ∀ i, (N i).card ≤ 2)
    (small : ∀ v, μ v ≤ σ) (nonneg : 0 ≤ σ)
    (pos : ∀ i, 0 ≤ W i) (budget : ∑ i, W i ≤ r) :
    ∑ v, μ v * (∑ i, if v ∈ N i then W i else 0) ≤ 2*σ*r := by
  have charge (i : I) : (∑ v, if v ∈ N i then μ v else 0) ≤ 2*σ := by
    rw [Fintype.sum_ite_mem]
    calc
      _ ≤ ∑ _v ∈ N i, σ := sum_le_sum fun v _ => small v
      _ = ((N i).card : ℝ) * σ := by simp
      _ ≤ 2 * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast pair i) nonneg
  calc
    _ = ∑ i, (∑ v, if v ∈ N i then μ v else 0) * W i := by
      simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [sum_comm]
    _ ≤ ∑ i, 2*σ * W i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (charge i) (pos i)
    _ = 2*σ * ∑ i, W i := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (mul_nonneg zero_le_two nonneg)

/-- The earlier crossing syndrome is determined by the later one and one bit. -/
theorem shift {V : Type} [DecidableEq V] (tails : Finset V) (i : V)
    (fresh : i ∉ tails) (coeff bit : V → ZMod 2) :
    (∑ j ∈ insert i tails, coeff j * bit j) =
      coeff i * bit i + ∑ j ∈ tails, coeff j * bit j := by
  exact sum_insert fresh

/-- Walk from a heavy empty prefix to a heavy empty suffix. -/
theorem adjacent (m : Nat) (pos : 0 < m) (A B : Nat → Prop)
    (left : A 0) (right : B m) (cover : ∀ i, 0 < i → i < m → A i ∨ B i) :
    ∃ j, j < m ∧ A j ∧ B (j+1) := by
  classical
  by_contra deny
  have step : ∀ i, i < m → A i := by
    intro i
    induction i with
    | zero => exact fun _ => left
    | succ i ih =>
      intro h
      exact (cover (i+1) (by omega) h).resolve_right
        fun b => deny ⟨i, by omega, ih (by omega), b⟩
  exact deny ⟨m-1, by omega, step _ (by omega), by rwa [Nat.sub_add_cancel pos]⟩

#print axioms lightTrace
#print axioms shift
#print axioms adjacent

end LightCubicCut
