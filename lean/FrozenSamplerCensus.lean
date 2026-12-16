import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FrozenSampler
open Finset

/-- The sample list is stored newest first. A counted occurrence has
enough *earlier* witnesses at the same address and symbol. -/
def excess {A : Type} [DecidableEq A] (k : ℕ) : List A → ℕ
  | [] => 0
  | a :: l => excess k l + if k ≤ l.count a then 1 else 0

theorem census {A : Type} [Fintype A] [DecidableEq A] (k : ℕ) (l : List A) :
    (∑ a, min k (l.count a)) + excess k l = l.length := by
  induction l with
  | nil => simp [excess]
  | cons x l ih =>
    have step : ∀ a, min k ((x :: l).count a) =
        min k (l.count a) + if a = x then (if k ≤ l.count x then 0 else 1) else 0 := by
      intro a
      by_cases same : a = x
      · subst a
        simp only [List.count_cons_self, ↓reduceIte]
        split <;> omega
      · simp [List.count_cons, same, Ne.symm same]
    simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte, excess, List.length_cons]
    split <;> omega

/-- A witness may suppress true counts differently on every query.
Even so a lower bound on its total near the same population cap
controls all its missing mass on that batch. -/
theorem undercount {I : Type} [Fintype I] (top seen : I → ℕ)
    (honest : ∀ i, seen i ≤ top i) (reference gap : ℕ)
    (close : ∑ i, top i ≤ reference + gap)
    (floor : reference ≤ ∑ i, seen i + gap) :
    ∑ i, (top i - seen i) ≤ 2 * gap := by
  have pay : ∑ i, (top i - seen i) + ∑ i, seen i = ∑ i, top i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (honest i)
  omega

#print axioms census
#print axioms undercount
end FrozenSampler
