import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Distinct tests can occupy arbitrarily many indices of one contraction.
   A directed edge carries the squared mass between two test types, scaled
   by a cap at its source. Its other endpoint can be fixed if the chosen
   types avoid a small set, which may depend on the edge. -/
namespace SeparatedTypes

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem count (i : V) (b : Finset V) (hi : i ∉ b) {k : ℕ} (hk : b.card ≤ k) :
    (univ : Finset V).powerset.card ≤ 2^(k+1) * (Icc {i} (univ \ b)).card := by
  have h : ({i} : Finset V) ⊆ univ \ b := by simp [hi]
  rw [card_powerset, card_Icc_finset h, ← pow_add, card_sdiff (subset_univ b),
    card_singleton]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def paid (src : E → V) (ban : E → Finset V) (w : E → ℝ) (s : Finset V) :=
  ∑ e, if src e ∈ s ∧ s ⊆ univ \ ban e then w e else 0

theorem keep (src : E → V) (ban : E → Finset V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hb : ∀ e, src e ∉ ban e)
    {k : ℕ} (hk : ∀ e, (ban e).card ≤ k) :
    ∃ s, (∑ e, w e) ≤ 2^(k+1) * paid src ban w s := by
  let ss := (univ : Finset V).powerset
  have h : ∑ _s ∈ ss, (∑ e, w e) ≤ ∑ s ∈ ss, (2:ℝ)^(k+1) * paid src ban w s := by
    unfold paid
    simp_rw [mul_sum]
    rw [sum_comm, sum_comm (s := ss)]
    apply sum_le_sum
    intro e _
    have hp : ss.filter (fun s => src e ∈ s ∧ s ⊆ univ \ ban e) =
        Icc {src e} (univ \ ban e) := by
      ext
      simp [ss]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, hp, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ← mul_assoc, mul_comm _ ((2:ℝ)^(k+1))]
    apply mul_le_mul_of_nonneg_right _ (hw e)
    exact_mod_cast count (src e) (ban e) (hb e) (hk e)
  obtain ⟨s, _, hs⟩ := exists_le_of_sum_le (s := ss)
    ⟨∅, by simp [ss]⟩ h
  exact ⟨s, hs⟩

#print axioms count
#print axioms keep
end SeparatedTypes
