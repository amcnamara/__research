import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A prefix can be exposed by either a block of private rows
or an interval of old variables. Choose these coordinates independently.
Each cut tape has nonnegative weight, possibly scaled by the size of
its parity baseline. -/

namespace PrivateRows
open Finset
variable {T A B : Type*} [Fintype T] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

omit [Nonempty A] [Nonempty B] in
theorem exposed (S : Finset A) (U : Finset B) (h : ℕ)
    (a : S.card ≤ h) (b : U.card ≤ h) :
    ((univ : Finset (A × B)) \ (Sᶜ ×ˢ Uᶜ)).card ≤
      Fintype.card A * Fintype.card B -
      (Fintype.card A - h) * (Fintype.card B - h) := by
  rw [card_sdiff (subset_univ _), card_univ, Fintype.card_prod,
      card_product, card_compl, card_compl]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul (Nat.sub_le_sub_left a _)
    (Nat.sub_le_sub_left b _)) _

theorem choose (S : T → Finset A) (U : T → Finset B) (h : ℕ)
    (a : ∀ t, (S t).card ≤ h) (b : ∀ t, (U t).card ≤ h)
    (w : T → ℝ) (nn : ∀ t, 0 ≤ w t) :
    ∃ z : A × B, (Fintype.card (A × B) : ℝ) *
         (∑ t, if z ∈ (S t)ᶜ ×ˢ (U t)ᶜ then 0 else w t) ≤
      ((Fintype.card A * Fintype.card B -
      (Fintype.card A - h) * (Fintype.card B - h) : ℕ) : ℝ) * ∑ t, w t := by
  let p := Fintype.card A * Fintype.card B -
      (Fintype.card A - h) * (Fintype.card B - h)
  let W (z : A × B) (t : T) := if z ∈ (S t)ᶜ ×ˢ (U t)ᶜ then (0:ℝ) else w t
  have total : (∑ z, ∑ t, W z t) ≤ (p:ℝ) * ∑ t, w t := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum (fun t _ => ?_)
    let V := (S t)ᶜ ×ˢ (U t)ᶜ
    have eq : (∑ z, W z t) = ∑ _z ∈ univ \ V, w t := by
      have e : univ \ V = univ.filter (fun z => z ∉ V) := by ext; simp
      rw [e, sum_filter]
      simp only [W, V, ite_not]
    rw [eq, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (exposed _ _ h (a t) (b t))) (nn t)
  obtain ⟨z,_,small⟩ := exists_min_image univ (fun z => ∑ t, W z t) univ_nonempty
  refine ⟨z, le_trans ?_ total⟩
  have hle := sum_le_sum small
  simpa [sum_const, nsmul_eq_mul, W] using hle

#print axioms choose
end PrivateRows
