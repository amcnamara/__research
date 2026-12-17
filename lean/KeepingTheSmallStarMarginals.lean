import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the unfavorable choices for the paired old letters.
The new rational weights are within a factor two on every retained atom.
The reproduction identities are exact. -/

namespace KeepingTheSmallStarMarginals
open Finset
variable {I : Type} [Fintype I] [Nonempty I]
abbrev V (I : Type) := I → ℚ

omit [Nonempty I] in
theorem small (t : I → I → ℚ) (u : V I) (i : I)
    (row : ∑ j, |t i j| ≤ 1/4) (m : ℚ) (hm : 0 ≤ m)
    (h : ∀ j, |u j| ≤ m) :
    |∑ j, t i j * u j| ≤ m/4 := by
  calc
    _ ≤ ∑ j, |t i j * u j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |t i j| * m := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ ≤ m/4 := by rw [← sum_mul]; linarith [mul_le_mul_of_nonneg_right row hm]

def op (t : I → I → ℚ) : V I →ₗ[ℚ] V I where
  toFun u i := ∑ j, t i j * u j
  map_add' u v := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' a u := by ext i; simp [mul_sum,mul_left_comm]

theorem correction (t : I → I → ℚ) (row : ∀ i, ∑ j, |t i j| ≤ 1/4) :
    ∃ u : V I, (∀ i, u i = 1 + ∑ j, t i j * u j) ∧
      ∀ i, 1/2 ≤ u i ∧ u i ≤ 2 := by
  let L := (LinearMap.id : V I →ₗ[ℚ] V I) - op t
  have zero (v : V I) (hv : L v = 0) : v = 0 := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
    have b := small t v i (row i) |v i| (abs_nonneg _) (fun j => hi j (mem_univ j))
    have h : v i - ∑ j, t i j * v j = 0 := congrFun hv i
    rw [← sub_eq_zero.mp h] at b
    funext j
    apply abs_eq_zero.mp
    have := hi j (mem_univ j)
    linarith [abs_nonneg (v j)]
  have inj : Function.Injective L := fun _ _ eq =>
    sub_eq_zero.mp (zero _ (by rw [map_sub,eq,sub_self]))
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp inj (fun _ => 1)
  have iden (i : I) : u i = 1 + ∑ j, t i j * u j := by
    have h : u i - ∑ j, t i j * u j = 1 := congrFun hu i
    linarith
  refine ⟨u,iden,?_⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |u j|) univ_nonempty
  have b (j : I) := small t u j (row j) |u i| (abs_nonneg _) (fun l => hi l (mem_univ l))
  have c := abs_add_le (1 : ℚ) (∑ j, t i j * u j)
  rw [← iden i,abs_one] at c
  intro j
  obtain ⟨m,n⟩ := abs_le.mp (b j)
  constructor <;> linarith [b i,iden j]


omit [Nonempty I] in
/-- For a bad atom j the reproduction sum is p j times f j.
For a retained atom j its column and q j are both zero. -/
theorem reproduce (p q u f : V I) (t : I → I → ℚ)
    (solution : ∀ i, u i = 1 + ∑ j, t i j * u j)
    (kernel : ∀ j, ∑ i, p i * f i * t i j = q j * f j) :
    ∑ i, (p i - q i) * u i * f i = ∑ i, p i * f i := by
  have part : ∀ i, (p i - q i) * u i * f i =
      p i * f i + (∑ j, p i * f i * t i j * u j) - q i * f i * u i := by
    intro i
    have e : (∑ j, p i * f i * t i j * u j) =
        p i * f i * ∑ j, t i j * u j := by simp [mul_sum,mul_assoc]
    rw [e,← sub_eq_iff_eq_add'.mpr (solution i)]
    ring
  simp_rw [part]
  rw [sum_sub_distrib,sum_add_distrib,sum_comm (f := fun i j => p i * f i * t i j * u j)]
  simp_rw [← sum_mul,kernel]
  ring

#print axioms correction
#print axioms reproduce
end KeepingTheSmallStarMarginals
