import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Order the products by total filtration. For each test column take
the dual coordinate that flips its first available unit to the side
indicator. The two stated top-coefficient conditions are the inputs. -/
namespace PuncturedSides

open Finset

variable {K I A : Type*} [Field K] [Fintype I] [Fintype A]

theorem support [DecidableEq K] (d : I → K) (v : A → I → K)
    (level : A → ℕ) (read : A → (I → K) →ₗ[K] K)
    (flip : ∀ i, read i (d * v i) ≠ 0)
    (kill : ∀ i j, i ≠ j → level j ≤ level i → read i (d * v j) = 0) :
    Fintype.card A ≤ Fintype.card {x // d x ≠ 0} := by
  classical
  let f : A → {x // d x ≠ 0} → K := fun a x => d x * v a x
  have li : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h a
    by_contra hc
    let s := univ.filter fun j => c j ≠ 0
    have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _,hc⟩
    obtain ⟨i, hi, hm⟩ := exists_max_image s level ⟨a,ha⟩
    have ext : ∑ j, c j • (d * v j) = 0 := by
      ext x
      by_cases e : d x = 0
      · simp [sum_apply,e]
      · simpa [sum_apply,f] using congrFun h (⟨x,e⟩ : {x // d x ≠ 0})
    have zero := congrArg (read i) ext
    rw [map_sum,map_zero,sum_eq_single i] at zero
    · rw [map_smul,smul_eq_mul] at zero
      exact mul_ne_zero (mem_filter.mp hi).2 (flip i) zero
    · intro j _ hji
      by_cases z : c j = 0
      · simp [z]
      · simp [kill i j (Ne.symm hji) (hm j (mem_filter.mpr ⟨mem_univ _,z⟩))]
    · simp
  simpa using li.fintype_card_le_finrank

#print axioms support
end PuncturedSides
