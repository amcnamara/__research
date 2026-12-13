import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SignedTokenCharacters

theorem extract {J E K : Type} [Fintype J] [Fintype E] [Field K]
    (wt : E → K) (good : E → Prop) [DecidablePred good]
    (char : J → E → K)
    (odd : (Fintype.card J : K) = 1)
    (on : ∀ e, good e → ∀ j, char j e = 1)
    (twist : ∀ e, ¬good e → ∃ a : K, a ≠ 1 ∧
      ∃ σ : Equiv.Perm J, ∀ j, char (σ j) e = a * char j e) :
    (∑ j, ∑ e, wt e * char j e) = ∑ e, if good e then wt e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  by_cases h : good e
  · simp [h, on e h, odd]
  · obtain ⟨a, ha, σ, hσ⟩ := twist e h
    have same : a * (∑ j, char j e) = ∑ j, char j e := by
      rw [Finset.mul_sum]
      simp_rw [← hσ]
      exact Equiv.sum_comp σ (fun j => char j e)
    have van : (∑ j, char j e) = 0 := by
      by_contra ne
      exact ha (mul_right_cancel₀ ne (same.trans (one_mul _).symm))
    simp [h, van]

#print axioms extract
end SignedTokenCharacters
