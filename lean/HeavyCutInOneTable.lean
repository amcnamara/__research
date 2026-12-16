import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common correlation table for a mixture of proposed corrected
parities. Changing the table with each term would lose the witness pair. -/
namespace HeavyCutInOneTable
open scoped Classical

variable {T I : Type*} [Fintype T] [Fintype I]

/-- On a finite list of characters the moment matrix breaks into
signed all-ones blocks. The coefficients of a sum of characters can be
arbitrary reals, including Fourier coefficients of the correction. -/
theorem blocks {S B : Type*} [Fintype S] [Fintype B]
    (group : S → B) (amplitude : S → ℝ) :
    0 ≤ ∑ i, ∑ j, if group i = group j then amplitude i * amplitude j else 0 := by
  let g (b : B) (i : S) := if b = group i then amplitude i else 0
  have h (i j : S) :
      (if group i = group j then amplitude i * amplitude j else 0)
      = ∑ b, g b i * g b j := by
    simp [g, ite_mul, mul_ite, eq_comm]
  simp only [h]
  simp_rw [show ∀ i, (∑ j, ∑ b, g b i * g b j) = ∑ b, ∑ j, g b i * g b j
    from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro b _
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

/-- With twice as many tags as cuts the heaviest weight times the
tag count is at least two. Its sign was made constant. Thus some
off-diagonal mean correlation strictly exceeds one over the tag count. -/
theorem obstruction (w : I → ℝ) (K : I → T → T → ℝ)
    (j : I) (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (diag : ∀ i t, K i t t = 1) (fixed : ∀ x y, K j x y = 1)
    (gram : ∀ i, 0 ≤ ∑ x, ∑ y, K i x y)
    (heavy : 2 ≤ w j * (Fintype.card T : ℝ))
    (τ : ℝ) (scale : τ * (Fintype.card T : ℝ) = 1) :
    ∃ x y, x ≠ y ∧ τ < ∑ i, w i * K i x y := by
  let n : ℝ := Fintype.card T
  let P (x y : T) := ∑ i, w i * K i x y
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have lower : 2 * n ≤ ∑ x, ∑ y, P x y := by
    calc
      _ ≤ w j * n * n := mul_le_mul_of_nonneg_right heavy hn
      _ = w j * (∑ x, ∑ y, K j x y) := by simp [fixed, n, mul_assoc]
      _ ≤ ∑ i, w i * (∑ x, ∑ y, K i x y) :=
        Finset.single_le_sum (f := fun i => w i * (∑ x, ∑ y, K i x y))
          (fun i _ => mul_nonneg (nn i) (gram i)) (Finset.mem_univ j)
      _ = _ := by
        simp only [Finset.mul_sum, P]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  by_contra h
  have upper (x : T) : ∑ y, P x y ≤ 2 - τ := by
    calc
      _ ≤ ∑ y, (τ + if x = y then 1 - τ else 0) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases e : x = y
        · subst y
          simp [P, diag, total]
        · simp only [if_neg e, add_zero]
          exact le_of_not_gt (fun hxy => h ⟨x, y, e, hxy⟩)
      _ = _ := by
        simp [Finset.sum_add_distrib]
        linarith
  have bound := lower.trans (Finset.sum_le_sum (s := Finset.univ) (fun x _ => upper x))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  unfold n at bound
  linarith

#print axioms blocks
#print axioms obstruction
end HeavyCutInOneTable
