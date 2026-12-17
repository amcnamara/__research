import OldAddressProjection
import QuadraticFreeRestriction

/-!
Eliminate one unrefuted factor even after repeated semantic conclusions
from low rows. The test factor may itself have been refuted. The space of
test lines includes every Boolean consequence of its own low rows; only
the multiplication rule has a degree budget.
-/

namespace TwoFactorQuadraticInference
open OldAddressProjection
open QuadraticFreeRestriction (Quad Cube Corners Rules)

variable {K I B X : Type} [Field K] [DecidableEq I] [Fintype I] [Fintype B]

/-- 'rightLow' selects the premises allowed in a semantic step on the
    test alone. 'contract' follows from the degree bound on the pullback
    of a premise. -/
structure Data (R : Rules K X) (I B : Type) [DecidableEq I] [Fintype I] [Fintype B] where
  S : Space K (Cube I)
  T : Space K B
  ρ : Cube I → B → X
  live : (1 : Cube I → K) ∉ S.lines
  checks : ∀ f ∈ S.lines, ∀ i j, Nonempty (Corners f i j)
  ax : ∀ f, R.ax f → Orthogonal S T (fun a b => f (ρ a b))
  wire : ∀ x f, R.mult x f → Wire S T (fun a b => x (ρ a b))
  room : ∀ x f, R.mult x f →
    (∀ b, (fun a => f (ρ a b)) ∈ S.low) ∧ (∀ a, (fun b => f (ρ a b)) ∈ T.low)
  contract : ∀ f, R.low f → ∀ q : B → K, Quad (fun a => ∑ b, q b * f (ρ a b))
  rightLow : (B → K) → Prop
  pass : ∀ f, R.low f → ∀ a, rightLow (fun b => f (ρ a b))
  semantic : ∀ g : B → K,
    (∀ b, (∀ v ∈ T.lines, rightLow v → v b = 0) → g b = 0) → g ∈ T.lines

variable {R : Rules K X} (D : Data R I B) {f : X → K}

theorem each (low : R.low f) (h : Orthogonal D.S D.T (fun a b => f (D.ρ a b))) (a : Cube I) :
    (fun b => f (D.ρ a b)) ∈ D.T.lines := by
  apply detect
  intro q hq
  have w : (fun i => ∑ b, q b * f (D.ρ i b)) ∈ D.S.lines :=
    detect (fun p hp => h p q hp hq)
  exact QuadraticFreeRestriction.quadraticZero D.live w (D.contract f low q) (D.checks _ w) a

theorem joint (h : QuadraticFreeRestriction.Proof R f) :
    Orthogonal D.S D.T (fun a b => f (D.ρ a b)) := by
  induction h with
  | start ax => exact D.ax _ ax
  | add _ _ ih jh => exact ih.add jh
  | scale c _ ih =>
    intro p q hp hq
    have e := congrArg (fun x => c * x) (ih p q hp hq)
    simpa only [Pi.smul_apply, smul_eq_mul, mul_zero, Finset.mul_sum, mul_left_comm] using e
  | step ok _ ih =>
    exact ih.wire (D.room _ _ ok).1 (D.room _ _ ok).2 (D.wire _ _ ok)
  | @semantic F g _ low valid ih =>
    have row (a) : (fun b => g (D.ρ a b)) ∈ D.T.lines := by
      apply D.semantic
      intro b hb
      apply valid
      intro v hv
      exact hb _ (each D (low v hv) (ih v hv) a) (D.pass v (low v hv) a)
    intro p q _ hq
    exact Finset.sum_eq_zero fun a _ => by rw [hq _ (row a), mul_zero]

theorem remove (h : QuadraticFreeRestriction.Proof R f)
    (v : B → K) (pure : ∀ a b, f (D.ρ a b) = v b) : v ∈ D.T.lines := by
  apply Orthogonal.remove D.live
  simpa only [pure] using joint D h

#print axioms each
#print axioms joint
#print axioms remove
end TwoFactorQuadraticInference
