import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Values of the projected affine constraints on the rejected family.
   Swapping two owner bits supplies feasible midpoints. -/
namespace HidingTwoDifferentForcedTrials

variable {I E C : Type}

theorem equations (a b c : ℝ) (h : a + b = 0) (g : b + c = 0)
    (k : a + c = 0) : a = 0 := by
  linarith

theorem distinctCuts (eqs : E → I → ℝ) (slack : C → I → ℝ)
    (third : ∀ i : I, ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (pairEq : ∀ e i j, i ≠ j → eqs e i + eqs e j = 0)
    (pairCut : ∀ c i j, i ≠ j → 0 ≤ slack c i + slack c j)
    (reject : ∀ i, (∀ e, eqs e i = 0) → ∃ c, slack c i < 0) :
    ∃ f : I → C, Function.Injective f ∧ ∀ i, slack (f i) i < 0 := by
  have misses (i : I) : ∃ c, slack c i < 0 := by
    apply reject
    intro e
    obtain ⟨j, k, ij, jk, ik⟩ := third i
    exact equations _ _ _ (pairEq e i j ij) (pairEq e j k jk) (pairEq e i k ik)
  let f := fun i => Classical.choose (misses i)
  have neg (i : I) : slack (f i) i < 0 := Classical.choose_spec (misses i)
  refine ⟨f, ?_, neg⟩
  intro i j same
  by_contra differ
  have h := neg i
  rw [same] at h
  exact (not_lt_of_ge (pairCut (f j) i j differ)) (add_neg h (neg j))

theorem supportCount [Fintype I] [Fintype C] (assign : I → C)
    (h : Function.Injective assign) : Fintype.card I ≤ Fintype.card C :=
  Fintype.card_le_of_injective _ h

#print axioms equations
#print axioms distinctCuts
#print axioms supportCount
end HidingTwoDifferentForcedTrials
