import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! Vertex potentials are normalized to zero away from a small
set of stars. This normalization must agree even when the total
charge is nonzero. A fixed character multiplier then takes each
vanishing class sum to another vanishing class sum. -/

namespace TernaryFlowTest
open Finset

variable {I A K U : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup A] [CommRing K]

def away (S : Finset I) (a : I → A) := ∀ i ∉ S, a i = 0

def grad (a : I → A) (i j : I) := a i - a j

theorem uniquePotential {f g : I → A} {S T : Finset I}
    (size : S.card + T.card < Fintype.card I)
    (hf : away S f) (hg : away T g) (same : grad f = grad g) : f = g := by
  have h : (S ∪ T).card < (univ : Finset I).card :=
    by rw [card_univ]; exact lt_of_le_of_lt (card_union_le S T) size
  obtain ⟨v,_,hv⟩ := exists_mem_not_mem_of_card_lt_card h
  have hS : f v = 0 := hf v (fun a => hv (mem_union_left T a))
  have hT : g v = 0 := hg v (fun a => hv (mem_union_right S a))
  funext i
  have H := congrFun (congrFun same i) v
  simpa [grad,hS,hT] using H

-- For a triangle the normalized potentials are supported respectively on
-- S ∪ T, T ∪ U and S ∪ U. A vertex outside the three sets is enough.
theorem triangle {f g l : I → A} {S T V : Finset I}
    (size : S.card + T.card + V.card < Fintype.card I)
    (hf : away (S∪T) f) (hg : away (T∪V) g) (hl : away (S∪V) l)
    (same : grad l = grad f + grad g) : l = f + g := by
  have h : ((S ∪ T) ∪ V).card < (univ : Finset I).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (le_trans (card_union_le (S ∪ T) V)
      (Nat.add_le_add_right (card_union_le S T) _)) size
  obtain ⟨v,_,hv⟩ := exists_mem_not_mem_of_card_lt_card h
  have hf' : f v = 0 := hf v (fun a => hv (mem_union_left V a))
  have hg' : g v = 0 := hg v (by simp only [mem_union] at *; tauto)
  have hl' : l v = 0 := hl v (by simp only [mem_union] at *; tauto)
  funext i
  have H := congrFun (congrFun same i) v
  simpa [grad,hf',hg',hl'] using H

-- w tests relative frequencies of two sources before the shift.
-- post tests a translated source against a fixed output character.
theorem translated (S : Finset U) (p : U → K)
    (w : U → U → K) (post : U → K)
    (zero : ∀ a ∈ S, ∑ b ∈ S, w a b * p b = 0)
    (law : ∀ a ∈ S, post a ≠ 0 → ∀ b ∈ S, post b = post a * w a b) :
    (∑ b ∈ S, post b * p b) = 0 := by
  by_cases h : ∀ a ∈ S, post a = 0
  · exact sum_eq_zero fun a ha => by rw [h a ha, zero_mul]
  push_neg at h
  obtain ⟨a,ha,H⟩ := h
  calc
    _ = ∑ b ∈ S, post a * (w a b * p b) := by
      apply sum_congr rfl
      intro b hb
      rw [law a ha H b hb,mul_assoc]
    _ = _ := by rw [← mul_sum,zero a ha,mul_zero]

#print axioms uniquePotential
#print axioms triangle
#print axioms translated
end TernaryFlowTest
