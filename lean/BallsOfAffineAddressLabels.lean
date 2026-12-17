import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! A separate radius for each centre. Compare the disjoint core
balls in one scale with the same reference volume, then charge a
disagreement only to outcomes beyond the larger radius. -/
namespace AffineAddressBalls
open Finset

variable {ι : Type*} [DecidableEq ι]

theorem overlap (s : Finset ι) (B : ι → Finset ι) (V : Finset ι)
    (hV : 0 < V.card) (m : ℕ)
    (hs : ∀ p ∈ s, B p ⊆ V)
    (mass : ∀ p ∈ s, V.card ≤ m * (B p).card)
    (sep : Set.PairwiseDisjoint (s : Set ι) B) :
    s.card ≤ m := by
  have u : s.biUnion B ⊆ V := by
    intro x hx
    obtain ⟨p, hp, hb⟩ := mem_biUnion.mp hx
    exact hs p hp hb
  have h := card_le_card u
  rw [card_biUnion sep] at h
  have b := sum_le_sum mass
  rw [sum_const, smul_eq_mul, ← mul_sum] at b
  exact le_of_mul_le_mul_right (b.trans (Nat.mul_le_mul_left m h)) hV

omit [DecidableEq ι] in
theorem pivot_sum (J : Finset ι) (a : ℝ) (v : Finset ι → ℝ)
    (h : ∀ s ∈ J.powerset, |v s| ≤ a ^ s.card) :
    |∑ s ∈ J.powerset, v s| ≤ (1+a)^J.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have h' := prod_one_add (f := fun _ : ι => a) J
  rw [show (∑ s ∈ J.powerset, a ^ s.card) = (1+a)^J.card from by
    simpa only [prod_const] using h'.symm]

theorem radii (c r d e t : ℝ)
    (he : e ≤ c*r) (hs : d ≤ c*r) (ht : t ≤ d + e) :
    t ≤ 2*c*r := by linarith

end AffineAddressBalls
#print axioms AffineAddressBalls.overlap
#print axioms AffineAddressBalls.pivot_sum
#print axioms AffineAddressBalls.radii
