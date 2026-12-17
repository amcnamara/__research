import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Sort subspaces along successive Boolean coordinates. Before sorting
an index we count agreement with its specified subspace, afterwards
the dimension on the one-side of the index. This also handles ties
and unequal dimensions in all intermediate layers.
-/

open Module Finset

namespace IndexComparison

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem unchanged (P Q H : Submodule K V) :
    finrank K ↥(P ⊓ H) + finrank K ↥(Q ⊓ H) ≤
    finrank K ↥((P ⊓ Q) ⊓ H) + finrank K ↥((P ⊔ Q) ⊓ H) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, add_comm]
  have e : (P ⊓ H) ⊓ (Q ⊓ H) = (P ⊓ Q) ⊓ H := by
    simp [inf_assoc, inf_left_comm, inf_comm]
  rw [e]
  exact Nat.add_le_add_left (Submodule.finrank_mono
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) _

theorem counted (P Q A B : Submodule K V) (sep : Disjoint A B) :
    finrank K ↥(P ⊓ A) + finrank K ↥(Q ⊓ B) ≤ finrank K ↥(P ⊔ Q) := by
  have h : Disjoint (P ⊓ A) (Q ⊓ B) := sep.mono inf_le_right inf_le_right
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h.eq_bot, finrank_bot, add_zero]
  exact Submodule.finrank_mono (sup_le_sup inf_le_left inf_le_left)

variable {X : Type*} [Fintype X] {n : ℕ}

theorem pair_sum (e : X ≃ X) (f g : X → ℕ)
    (h : ∀ x, f x + f (e x) ≤ g x + g (e x)) :
    ∑ x, f x ≤ ∑ x, g x := by
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e f, Equiv.sum_comp e g] at hh
  omega

noncomputable def dim (P : Submodule K V) := finrank K P

set_option maxHeartbeats 800000 in
theorem all_layers (L : ℕ → X → Submodule K V) (M : Fin n → Bool → Submodule K V)
    (b : X → Fin n → Bool) (t : Fin n → X ≃ X)
    (invol : ∀ j x, t j (t j x) = x)
    (toggle : ∀ j x, b (t j x) j = !(b x j))
    (same : ∀ i j x, i ≠ j → b (t j x) i = b x i)
    (sortPair : ∀ (j : Fin n) x, b x j = false →
      L (j.val+1) x = (L j.val x ⊓ L j.val (t j x)) ∧
      L (j.val+1) (t j x) = (L j.val x ⊔ L j.val (t j x)))
    (sep : ∀ j, Disjoint (M j false) (M j true)) (i : Fin n) :
    ∑ x, dim (L 0 x ⊓ M i (b x i)) ≤
    ∑ x, if b x i then dim (L n x) else 0 := by
  let c : ℕ → X → ℕ := fun j x =>
    if j ≤ i.val then dim (L j x ⊓ M i (b x i))
    else if b x i then dim (L j x) else 0
  have step : ∀ j : Fin n, ∑ x, c j x ≤ ∑ x, c (j.val+1) x := by
    intro j
    have base (x : X) (hx : b x j = false) :
        c j x + c j (t j x) ≤ c (j.val+1) x + c (j.val+1) (t j x) := by
      obtain ⟨lo, hi⟩ := sortPair j x hx
      rcases lt_trichotomy j.val i.val with h|h|h
      · have u := same i j x (fun e => (ne_of_lt h) (congrArg Fin.val e.symm))
        simp only [c, if_pos (Nat.le_of_lt h), if_pos (Nat.succ_le_of_lt h), lo, hi, u]
        exact unchanged (L j x) (L j (t j x)) (M i (b x i))
      · obtain rfl := Fin.ext h
        simp only [c, le_refl, if_true, Nat.not_succ_le_self, if_false, hx, toggle,
          Bool.not_false, Bool.false_eq_true, zero_add, hi]
        exact counted (L j x) (L j (t j x)) (M j false) (M j true) (sep j)
      · have u := same i j x (fun e => (ne_of_lt h) (congrArg Fin.val e))
        simp only [c, if_neg (not_le.mpr h), if_neg (show ¬ j.val+1 ≤ i.val by omega),
          u, lo, hi]
        cases b x i with
        | false => simp
        | true =>
          simp only [if_true]
          rw [add_comm (dim (_ ⊓ _))]
          exact (Submodule.finrank_sup_add_finrank_inf_eq (L j x) (L j (t j x))).ge
    refine pair_sum (t j) _ _ ?_
    intro x
    cases hx : b x j with
    | false => exact base x hx
    | true =>
      have ht := base (t j x) (by simp [toggle, hx])
      rw [invol, add_comm, add_comm (c (j.val+1) (t j x))] at ht
      exact ht
  have it (k : ℕ) (h : k ≤ n) : ∑ x, c 0 x ≤ ∑ x, c k x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (step ⟨k,h⟩)
  simpa only [c, if_pos (Nat.zero_le _), if_neg (not_le.mpr i.isLt)] using it n le_rfl

end IndexComparison

#print axioms IndexComparison.all_layers
