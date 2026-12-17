import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! A simultaneous, integral null vector with a prescribed unit coordinate.
No assumption that ordinary rational rank survives a change of ground ring. -/
namespace UnitWeightsForTheSelectedWord
open Finset
variable {I R Y : Type} [Fintype I] [Fintype R] [Fintype Y]

def UnitAt (A : R → I → ℤ) (i : I) : Prop :=
    ∃ c : I → ℤ, c i = 1 ∧ (∀ j, |c j| ≤ 1) ∧ ∀ r, ∑ j, c j * A r j = 0

theorem obstruction (A : R → I → ℤ) (K : ℤ) (bound : ∀ r i, |A r i| ≤ K)
    (bad : ∀ i, ¬ UnitAt A i) :
    2 ^ Fintype.card I ≤
      (2 * (Fintype.card I : ℤ) * K + 1).toNat ^ Fintype.card R := by
  classical
  let f (x : I → Bool) (j : I) : ℤ := if x j then 1 else 0
  let L := (Fintype.card I : ℤ) * K
  have cap (x : I → Bool) (r : R) : |∑ j, f x j * A r j| ≤ L := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have b (j : I) : |f x j * A r j| ≤ K := by
      specialize bound r j
      unfold f
      split
      · simpa using bound
      · simpa using le_trans (abs_nonneg _) bound
    simpa [L] using sum_le_sum (s := univ) (fun j _ => b j)
  let S (x : I → Bool) : R → Set.Icc (-L) L :=
    fun r => ⟨∑ j, f x j * A r j, abs_le.mp (cap x r)⟩
  have one (x y : I → Bool) (e : S x = S y) (i : I)
      (a : x i = true) (b : y i = false) : False := by
    refine bad i ⟨fun j => f x j - f y j, by simp [f,a,b], ?_, ?_⟩
    · intro j
      simp only [f]
      split <;> split <;> norm_num
    · intro r
      simp only [sub_mul, sum_sub_distrib, sub_eq_zero]
      exact congrArg Subtype.val (congrFun e r)
  have inj : Function.Injective S := by
    intro x y e
    funext i
    cases a : x i <;> cases b : y i
    · rfl
    · exact (one y x e.symm i b a).elim
    · exact (one x y e i a b).elim
    · rfl
  have h := Fintype.card_le_of_injective S inj
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fun,Fintype.card_Icc, Int.card_Icc] at h
  rwa [show L+1 - -L = 2 * (Fintype.card I : ℤ) * K + 1 by unfold L; ring] at h

omit [Fintype R] in
theorem imposed [DecidableEq I] (L : I → Y → ℤ) (G : I → Y → ℤ)
    (dual : ∀ i j, ∑ y, L j y * G i y = if j = i then 1 else 0)
    (H : R → Y → ℤ) (i : I)
    (good : UnitAt (fun r j => ∑ y, L j y * H r y) i) :
    ∃ W : Y → ℤ, ∑ y, W y * G i y = 1 ∧ (∀ r, ∑ y, W y * H r y = 0)
      ∧ ∀ y, |W y| ≤ ∑ j, |L j y| := by
  obtain ⟨c,one,small,kill⟩ := good
  refine ⟨fun y => ∑ j, c j * L j y, ?_, ?_, ?_⟩
  · simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,dual]
    simp [one]
  · intro r
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact kill r
  · intro y
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (small j) (abs_nonneg (L j y))

#print axioms obstruction
#print axioms imposed
end UnitWeightsForTheSelectedWord
