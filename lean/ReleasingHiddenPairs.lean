import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! Local alternatives need not succeed on independent core events.
Every subset contributes on a possibly different core slice. -/
namespace ReleasingHiddenPairs
open Finset
variable {ι α : Type*} [DecidableEq α]

/-- Distinct prescribed sets of broken edges really give disjoint families.
Here mark uses the parity at the core of the same word. -/
theorem separated {Ω : Finset α} {E : Finset ι} (mark : α → Finset ι)
    (F : Finset ι → Finset α) (inside : ∀ s ∈ E.powerset, F s ⊆ Ω)
    (correct : ∀ s ∈ E.powerset, ∀ x ∈ F s, mark x = s)
    (a q : ℝ) (one : ∀ s ∈ E.powerset, a * q ^ s.card ≤ ((F s).card : ℝ)) :
    a * (1+q) ^ E.card ≤ (Ω.card : ℝ) := by
  have hd : (E.powerset : Set (Finset ι)).PairwiseDisjoint F := by
    intro s hs t ht ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact ne ((correct s hs x hx).symm.trans (correct t ht x hy))
  have sub : E.powerset.biUnion F ⊆ Ω := by
    intro x hx
    obtain ⟨s, hs, h⟩ := mem_biUnion.mp hx
    exact inside s hs h
  have b := prod_one_add (f := fun _ : ι => q) E
  simp only [prod_const] at b
  rw [b, mul_sum]
  refine (sum_le_sum one).trans ?_
  have h := card_le_card sub
  rw [card_biUnion hd] at h
  exact_mod_cast h

/-- No simultaneous requests on an affine space. A single affine event
supplies a gain whenever both outcomes actually occur. Use "true" for
an active request, including a demand with no core literal. -/
theorem gain {V : Type*} (mix : V → V → V → V)
    (aff : (V → Bool) → Prop)
    (constant : ∀ c, aff fun _ => c)
    (linear : ∀ f, aff f → ∀ u v w, f (mix u v w) = ((f u ^^ f v) ^^ f w))
    (requests : Bool → (V → Bool) → Prop)
    (regular : ∀ c f, requests c f → aff f)
    (apart : ∀ f g, requests true f → requests false g →
      ∀ u, f u = true → g u = true → False) :
    ∃ h, aff h ∧ ∀ c f, requests c f → ∀ u, f u = true → h u = c := by
  by_cases hp : ∃ f u, requests true f ∧ f u = true
  · by_cases hn : ∃ g v, requests false g ∧ g v = true
    · obtain ⟨f, u, hf, fu⟩ := hp
      obtain ⟨g, v, hg, gv⟩ := hn
      refine ⟨f, regular true f hf, ?_⟩
      intro c q hq w qw
      cases c with
      | false =>
        cases hw : f w
        · rfl
        · exact (apart f q hf hq w hw qw).elim
      | true =>
        have fv : f v = false := Bool.eq_false_iff.mpr fun e => apart f g hf hg v e gv
        have gu : g u = false := Bool.eq_false_iff.mpr fun e => apart f g hf hg u fu e
        have gw : g w = false := Bool.eq_false_iff.mpr fun e => apart q g hq hg w qw e
        cases hw : f w
        · exfalso
          apply apart f g hf hg (mix u v w)
          · rw [linear f (regular true f hf), fu, fv, hw]
            rfl
          · rw [linear g (regular false g hg), gu, gv, gw]
            rfl
        · rfl
    · refine ⟨fun _ => true, constant true, ?_⟩
      intro c f hf u hu
      cases c
      · exact (hn ⟨f, u, hf, hu⟩).elim
      · rfl
  · refine ⟨fun _ => false, constant false, ?_⟩
    intro c f hf u hu
    cases c
    · rfl
    · exact (hp ⟨f, u, hf, hu⟩).elim

#print axioms separated
#print axioms gain
end ReleasingHiddenPairs
