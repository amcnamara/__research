import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/- The all-zero output selector is replaced by an independent fair cut.
   The contribution of that draw is therefore zero on distinct words. -/
namespace OneParityOnTheActivePrincipalMinor

variable {U S T : Type*} [Fintype U] [Fintype S] [Fintype T]

private theorem pairs {B : Type*} [Fintype B] (f : B → ℤ)
    (h : ∃ e : B ≃ B, ∀ b, f (e b) = -f b) :
    ∑ b, f b = 0 := by
  obtain ⟨e,he⟩ := h
  have ha := Equiv.sum_comp e f
  simp_rw [he] at ha
  rw [Finset.sum_neg_distrib] at ha
  linarith

variable [Zero T] [DecidableEq T]

theorem charge (good : U → Prop) [DecidablePred good]
    (score : U → S → T → ℤ)
    (miss : ∀ u, ¬ good u → ∀ t, ∃ e : S ≃ S, ∀ s, score u (e s) t = -score u s t)
    (live : ∀ u, good u → ∀ s, ∃ e : T ≃ T, ∀ t, score u s (e t) = -score u s t)
    (pin : ∀ u, good u → ∀ s, score u s 0 = 1) :
    (∑ u, ∑ s, ∑ t, if t = 0 then 0 else score u s t) =
      -((Finset.univ.filter good).card : ℤ) * Fintype.card S := by
  have term (u : U) :
      (∑ s, ∑ t, if t = 0 then 0 else score u s t) =
      if good u then -(Fintype.card S : ℤ) else 0 := by
    by_cases hg : good u
    · have step (s : S) :
          (∑ t, if t = 0 then 0 else score u s t) = -1 := by
        have hz := pairs (score u s) (live u hg s)
        have ht (t : T) : (if t = 0 then 0 else score u s t) =
            score u s t - (if t = 0 then score u s t else 0) := by
          by_cases h : t = 0 <;> simp [h]
        simp_rw [ht]
        simp [Finset.sum_sub_distrib, hz, pin u hg]
      simp [hg, step]
    · rw [if_neg hg, Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = 0
      · simp [ht]
      · simp_rw [if_neg ht]
        exact pairs (fun s => score u s t) (miss u hg t)
  simp_rw [term]
  rw [← Finset.sum_filter]
  simp

#print axioms charge
end OneParityOnTheActivePrincipalMinor
