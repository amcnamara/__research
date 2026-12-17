import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/- The answer is determined by the values of the named reports on
   the selected schedule. Selection can depend on every earlier report. -/
namespace FeedbackForNamedAddressFailures
open Finset

variable {I V T : Type*} [Fintype I] [Fintype V]

/-- At fixed anchors, every schedule has a free leaf of odd target
    coefficient. The leaf need not be common to all the schedules. -/
theorem replay [DecidableEq I] (select : V → I) (report : I → V → T)
    (path : ∀ i v w, report i v = report i w → select v = i → select w = i)
    (χ : V → ℚ) (score : I → T → ℚ)
    (flip : I → V ≃ V)
    (same : ∀ i v, report i (flip i v) = report i v)
    (toggle : ∀ i v, χ (flip i v) = -χ v) :
    (∑ v, χ v * score (select v) (report (select v) v)) = 0 := by
  let g (i : I) (v : V) :=
    if select v = i then χ v * score i (report i v) else 0
  have cancel (i : I) : ∑ v, g i v = 0 := by
    have h := Equiv.sum_comp (flip i) (g i)
    have swap (v : V) : g i (flip i v) = -g i v := by
      have iffPath : select (flip i v) = i ↔ select v = i :=
        ⟨path i _ _ (same i v), path i _ _ (same i v).symm⟩
      by_cases hv : select v = i <;> simp [g, iffPath, same, toggle, hv]
    simp only [swap, sum_neg_distrib] at h
    linarith
  have one (v : V) :
      χ v * score (select v) (report (select v) v) = ∑ i, g i v := by
    simp [g]
  simp_rw [one]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => cancel i

/-- The all-agree anchor patterns fit every menu entry. Only pay them
    once when counting how many patterns can carry a signed difference. -/
theorem shared (common : Finset V) (cover : I → Finset V) (f : V → ℚ)
    (h : ∀ i, common ⊆ cover i)
    (hit : ∀ v, f v ≠ 0 → ∃ i, v ∈ cover i)
    (bound : ∀ v, |f v| ≤ 1) :
    |∑ v, f v| ≤ (common.card : ℚ) +
      ∑ i, ((cover i).card - (common.card : ℚ)) := by
  classical
  let t (A : Finset V) (v : V) : ℚ := if v ∈ A then 1 else 0
  have mass (A : Finset V) : ∑ v, t A v = (A.card : ℚ) := by
    simp only [t, ← sum_filter]
    rw [show univ.filter (fun x => x ∈ A) = A by ext; simp]
    simp
  have nn (v : V) (i : I) : 0 ≤ t (cover i) v - t common v := by
    by_cases hc : v ∈ common
    · simp [t, hc, h i hc]
    · by_cases hi : v ∈ cover i <;> simp [t, hc, hi]
  have per (v : V) :
      |f v| ≤ t common v + ∑ i, (t (cover i) v - t common v) := by
    by_cases hv : f v = 0
    · rw [hv, abs_zero]
      exact add_nonneg (by by_cases hc : v ∈ common <;> simp [t, hc])
        (sum_nonneg fun i _ => nn v i)
    obtain ⟨i, hi⟩ := hit v hv
    have s := single_le_sum (f := fun j => t (cover j) v - t common v)
      (fun j _ => nn v j) (mem_univ i)
    have v1 : t (cover i) v = 1 := by simp [t, hi]
    change t (cover i) v - t common v ≤
      ∑ j, (t (cover j) v - t common v) at s
    rw [v1] at s
    exact (bound v).trans (sub_le_iff_le_add'.mp s)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun v _ => per v))
  rw [sum_add_distrib, mass, sum_comm]
  simp_rw [sum_sub_distrib, mass]
  exact le_rfl

#print axioms replay
#print axioms shared
end FeedbackForNamedAddressFailures
