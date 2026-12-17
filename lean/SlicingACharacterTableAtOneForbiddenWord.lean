import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Odd-characteristic part of the reduction from occurrence identities
to static clause certificates. Each slice is a coefficient on the other
variables of a Fourier polynomial. The eight normalized rows at a single
clause have orthogonal characters, equal to one on the banned point. -/

namespace ClauseSlices
open Finset

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem peel (c : I → I → K) (q : K) (hq : q ≠ 0)
    (x : I) (atPoint : ∀ j, c j x = 1)
    (ortho : ∀ i j, (∑ y, c i y * c j y) = if i = j then q else 0)
    (a : I → K) (zero : ∀ y, y ≠ x → (∑ j, c j y * a j) = 0) (i j : I) :
    a i = a j := by
  have key (b : I) : q * a b = ∑ t, a t := by
    calc
      _ = ∑ t, (∑ y, c b y * c t y) * a t := by simp [ortho, ite_mul]
      _ = ∑ y, c b y * ∑ t, c t y * a t := by
        simp_rw [sum_mul, mul_sum, mul_assoc]
        exact sum_comm
      _ = _ := by
        rw [sum_eq_single x]
        · simp [atPoint]
        · intro y _ h
          rw [zero y h, mul_zero]
        · simp
  exact mul_left_cancel₀ hq ((key i).trans (key j).symm)

-- b i is the excess of the i-th nonpivot support over the pivot s.
theorem pay (s : ℕ) (b : Fin 7 → ℕ) :
    8*s + (∑ i, (b i + 2*s)^2) ≤ (8*s + ∑ i, b i)^2 := by
  have z : (∑ i, b i ^ 2) ≤ (∑ i, b i) ^ 2 := by
    rw [sq (∑ i, b i), sum_mul]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact Nat.mul_le_mul_left _ (single_le_sum (fun i _ => Nat.zero_le (b i)) (mem_univ i))
  have h : s ≤ s^2 := by
    cases s with
    | zero => simp
    | succ n => nlinarith
  have f (i) : (b i + 2*s)^2 = b i ^ 2 + 4*s*b i + 4*s^2 := by ring
  simp_rw [f, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith [Nat.zero_le (s * ∑ i, b i)]

-- In a reference basis, columns off D are unchanged. Only rows
-- and columns indexed by D affect the determinant of a replacement.
theorem damaged (A B : Matrix I I K) (D : Finset I)
    (off : ∀ i ∉ D, ∀ j, A j i = B j i)
    (diag : ∀ i ∉ D, ∀ j ≠ i, A j i = 0)
    (block : ∀ i ∈ D, ∀ j ∈ D, A j i = B j i) :
    A.det = B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  by_cases fixed : ∀ i ∉ D, σ i = i
  · congr 1
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · apply block _ hi
      by_contra ho
      apply ho
      rw [σ.injective (fixed (σ i) ho)]
      exact hi
    · exact off _ hi _
  push_neg at fixed
  obtain ⟨i, ho, ne⟩ := fixed
  have ha := diag i ho (σ i) ne
  have hb := (off i ho (σ i)).symm.trans ha
  rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) ha,
      prod_eq_zero (f := fun j => B (σ j) j) (mem_univ i) hb]

#print axioms peel
#print axioms pay
#print axioms damaged
end ClauseSlices
