import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rotations from repeated signed clause reflections.
Only the selected edge of a pair of row products is required to switch signs.
No involution or commutation is assumed away from parameter zero. -/

namespace NeighborFromClausePhases
noncomputable section

section Derivative
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

/-- Moving the controls contributes no first-order term for an identity loop. -/
theorem controls {l u v : ℝ → A} {dl du dv : A}
    (hl : HasDerivAt l dl 0) (hu : HasDerivAt u du 0)
    (hv : HasDerivAt v dv 0) (zero : l 0 = 1)
    (cancel : ∀ t, u t * v t = 1) :
    HasDerivAt (fun t => u t * l t * v t) (u 0 * dl * v 0) 0 := by
  have rel := (hu.mul hv).unique
    (show HasDerivAt (fun t => u t * v t) 0 (0 : ℝ) by
      simp_rw [cancel]
      exact hasDerivAt_const _ _)
  have h := (hu.mul hl).mul hv
  rw [zero, mul_one, mul_one, add_mul, add_right_comm, rel, zero_add] at h
  exact h

/-- Echo the loop by a second moving control. -/
theorem echo {l li u v : ℝ → A} {dl du dv : A}
    (hl : HasDerivAt l dl 0) (hi : HasDerivAt li (-dl) 0)
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0)
    (zero : l 0 = 1) (invzero : li 0 = 1) (cancel : ∀ t, u t * v t = 1) :
    HasDerivAt (fun t => l t * (u t * li t * v t)) (dl - u 0 * dl * v 0) 0 := by
  have h := hl.mul (controls hi hu hv invzero cancel)
  simp only [zero, invzero, mul_one, one_mul, cancel, mul_neg, neg_mul, sub_eq_add_neg] at h ⊢
  exact h

theorem twice {a b : ℝ → A} {da db : A}
    (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) :
    HasDerivAt (fun t => b t * a t * (b t * a t))
      ((db * a 0 + b 0 * da) * (b 0 * a 0) +
        b 0 * a 0 * (db * a 0 + b 0 * da)) 0 :=
  (hb.mul ha).mul (hb.mul ha)
end Derivative

/-- The two differentiated row products at a one-bit change, with each
derivative equal to 1 if its failure changes and 0 otherwise. -/
def flip (a b : Bool) : ℝ := if a = b then 0 else 1
def phase (a : Bool) : ℝ := if a then -1 else 1

theorem swapped (a b c d : Bool) :
    (flip b d * phase c + phase b * flip a c) * (phase d * phase c) +
      phase b * phase a * (flip b d * phase c + phase b * flip a c) =
      if (a ≠ c ∧ b ≠ d ∧ a ≠ b) then 4 * phase a else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [flip, phase]

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- w is the tilted solution divided by its computational coefficient.
v is its nonconstant part after extracting the one-bit slope. -/
theorem hit {o v ψ near : E} {τ : ℝ} (nonneg : 0 ≤ τ)
    (perp : ⟪o + τ • v, ψ⟫_ℝ = 0)
    (one : (2 : ℝ) / 3 ≤ ⟪v, near⟫_ℝ)
    (acc : ‖v‖ * ‖near - ψ‖ ≤ (1 : ℝ) / 6) :
    τ^2 / 4 ≤ ⟪o, ψ⟫_ℝ ^ 2 := by
  have h := (real_inner_le_norm v (near - ψ)).trans acc
  rw [inner_sub_right] at h
  have hv : (1 : ℝ) / 2 ≤ ⟪v, ψ⟫_ℝ := by linarith
  rw [inner_add_left, real_inner_smul_left] at perp
  have hneg : τ / 2 ≤ -⟪o, ψ⟫_ℝ := by
    linarith [mul_le_mul_of_nonneg_left hv nonneg]
  nlinarith

end
end NeighborFromClausePhases
#print axioms NeighborFromClausePhases.controls
#print axioms NeighborFromClausePhases.echo
#print axioms NeighborFromClausePhases.twice
#print axioms NeighborFromClausePhases.swapped
#print axioms NeighborFromClausePhases.hit
