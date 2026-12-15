import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Exact residual feasibility once the two half-law tables give the five inequalities.
   The targets d and f are lower bounds on the respective early-return probabilities.
   x and y are stopping probabilities on equal and different paired permissions. -/
namespace EarlyReturnsAfterOneParity

def Feasible (e d f : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    x / 2 + y / 4 ≤ e ∧ d ≤ (x+y)/2 ∧ f ≤ (3*x+y)/4

theorem region (e d f : ℝ) (he : 0 ≤ e) (hcap : e ≤ 3/4) :
    Feasible e d f ↔
      d ≤ 2*e ∧ d ≤ e+1/4 ∧ 2*f ≤ 3*e ∧ f ≤ e+1/4 ∧ d+2*f ≤ 4*e := by
  constructor
  · rintro ⟨x,y,x0,x1,y0,y1,c,D,F⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨d1,d2,f1,f2,joint⟩
    let x := max (max 0 (2*e-1/2)) (4*(f-e))
    have low : 0 ≤ x ∧ 2*e-1/2 ≤ x := by
      have h : max 0 (2*e-1/2) ≤ x := le_max_left _ _
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    have hx : 4*(f-e) ≤ x := le_max_right _ _
    have upper : x ≤ 1 ∧ x ≤ 2*e ∧ x ≤ 4*e-2*d := by
      refine ⟨?_,?_,?_⟩ <;> unfold x <;> simp only [max_le_iff] <;>
        refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
    rcases upper with ⟨x1,xe,xd⟩
    exact ⟨x,4*e-2*x,low.1,x1,by linarith,by linarith [low.2],by linarith,
      by linarith,by linarith⟩

theorem common (e t : ℝ) (he : 0 ≤ e) (hcap : e ≤ 3/4) :
    Feasible e t t ↔ t ≤ 4*e/3 := by
  rw [region _ _ _ he hcap]
  constructor
  · rintro ⟨_,_,_,_,h⟩
    linarith
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms region
#print axioms common
end EarlyReturnsAfterOneParity
