import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination

namespace CubicFrobeniusPlane
variable {K : Type*} [Field K] [CharP K 2]

def wedge (u x : K × K) : K := u.1 * x.2 - u.2 * x.1

def solves (a b c d : K) (x : K × K) : Prop :=
  x.1 ^ 2 = a * x.1 + b * x.2 ∧ x.2 ^ 2 = c * x.1 + d * x.2

/-- Every nonzero determinant between two solutions is the same. -/
theorem orientation {a b c d : K} {u x : K × K}
    (hu : solves a b c d u) (hx : solves a b c d x) :
    wedge u x = 0 ∨ wedge u x = a * d - b * c := by
  have h : wedge u x ^ 2 = wedge u x * (a * d - b * c) := by
    have subSq (s t : K) : (s - t)^2 = s^2 - t^2 := by
      rw [CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.sub_eq_add]
    unfold wedge
    rw [subSq, mul_pow, mul_pow, hu.1, hu.2, hx.1, hx.2]
    ring
  exact (mul_eq_zero.mp (show wedge u x * (wedge u x - (a * d - b * c)) = 0 by
    linear_combination h)).imp_right sub_eq_zero.mp

/-- The two simultaneous polar checks reduce to these coordinate equations
    over the half-size field. No nonsingularity assumption on the map. -/
theorem at_most_four (a b c d : K) (S : Finset (K × K))
    (hs : ∀ x ∈ S, solves a b c d x) : S.card ≤ 4 := by
  classical
  by_cases h : ∃ u ∈ S, ∃ v ∈ S, wedge u v ≠ 0
  · obtain ⟨u, hu, v, hv, hi⟩ := h
    let w := a * d - b * c
    refine le_trans (Finset.card_le_card_of_injOn
      (s := S) (t := {(0,0), (0,w), (w,0), (w,w)})
      (fun x => (wedge u x, wedge v x)) ?_ ?_) Finset.card_le_four
    · intro x hx
      rcases orientation (hs u hu) (hs x hx) with h₁|h₁ <;>
        rcases orientation (hs v hv) (hs x hx) with h₂|h₂ <;> simp [h₁, h₂, w]
    · intro x _ y _ e
      have f : wedge u x = wedge u y := congrArg Prod.fst e
      have g : wedge v x = wedge v y := congrArg Prod.snd e
      unfold wedge at *
      apply Prod.ext
      · apply mul_left_cancel₀ hi
        linear_combination v.1 * f - u.1 * g
      · apply mul_left_cancel₀ hi
        linear_combination v.2 * f - u.2 * g
  push_neg at h
  have first : ∃ s : K, ∀ x ∈ S, x.1 = 0 ∨ x.1 = s := by
    by_cases e : ∃ u ∈ S, u.1 ≠ 0
    · obtain ⟨u, hu, hn⟩ := e
      refine ⟨u.1, fun x hx => ?_⟩
      have r := h u hu x hx
      unfold wedge at r
      have k : u.1 * (x.1 * (x.1 - u.1)) = 0 := by
        linear_combination u.1 * (hs x hx).1 - x.1 * (hs u hu).1 + b * r
      exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left hn)).imp_right sub_eq_zero.mp
    push_neg at e
    exact ⟨0, fun x hx => Or.inl (e x hx)⟩
  have second : ∃ s : K, ∀ x ∈ S, x.2 = 0 ∨ x.2 = s := by
    by_cases e : ∃ u ∈ S, u.2 ≠ 0
    · obtain ⟨u, hu, hn⟩ := e
      refine ⟨u.2, fun x hx => ?_⟩
      have r := h u hu x hx
      unfold wedge at r
      have k : u.2 * (x.2 * (x.2 - u.2)) = 0 := by
        linear_combination u.2 * (hs x hx).2 - x.2 * (hs u hu).2 - c * r
      exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_left hn)).imp_right sub_eq_zero.mp
    push_neg at e
    exact ⟨0, fun x hx => Or.inl (e x hx)⟩
  obtain ⟨x, hx⟩ := first
  obtain ⟨y, hy⟩ := second
  refine le_trans (Finset.card_le_card (t := {(0,0), (0,y), (x,0), (x,y)}) ?_)
    Finset.card_le_four
  intro z hz
  rcases hx z hz with h₁|h₁ <;> rcases hy z hz with h₂|h₂ <;>
    simp [Prod.ext_iff, h₁, h₂]

#print axioms at_most_four
end CubicFrobeniusPlane
