import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! The fixed-field readout for a wiring residue. Its 25 affine candidate
pairs and point at infinity agree with mathlib's projective rational
points. For the point-count definition of the trace see René Schoof,
*Elliptic Curves over Finite Fields and the Computation of Square Roots
mod p* (1985), §2, equation (4). -/
namespace PhysicalPnp.WiringCurve.Five

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Scalar := ZMod 5
def curve (c : Scalar) : WeierstrassCurve Scalar := ⟨0,0,0,c^2,1⟩
def On (c : Scalar) (xy : Scalar×Scalar) : Prop := xy.2^2=xy.1^3+c^2*xy.1+1
instance (c : Scalar) (xy : Scalar×Scalar) : Decidable (On c xy) := inferInstanceAs (Decidable (_=_))
def points (c : Scalar) := 1+(Finset.univ.filter (On c)).card
def trace (c : Scalar) : ℤ := 6-(points c:ℤ)

private theorem delta_all : ∀c : Scalar,(curve c).Δ≠0 := by decide +kernel

instance nonsingular (c : Scalar) : (curve c).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (delta_all c)⟩

private theorem local_iff (c x y : Scalar) : (curve c).toAffine.Nonsingular x y ↔ On c (x,y) := by
  rw [←WeierstrassCurve.Affine.equation_iff_nonsingular,WeierstrassCurve.Affine.equation_iff]
  simp [On,curve,WeierstrassCurve.toAffine]

private def rationalEquiv (c : Scalar) : (curve c).toAffine.Point ≃ Option {xy : Scalar×Scalar // On c xy} where
  toFun
    | .zero=>none
    | .some (x:=x) (y:=y) h=>some ⟨(x,y),(local_iff c x y).mp h⟩
  invFun
    | none=>.zero
    | some ⟨(x,y),h⟩=>.some ((local_iff c x y).mpr h)
  left_inv p:=by cases p <;> rfl
  right_inv p:=by rcases p with _|⟨⟨x,y⟩,h⟩ <;> rfl

theorem projective_count (c : Scalar) : Nat.card (curve c).toProjective.Point=points c := by
  rw [Nat.card_congr ((WeierstrassCurve.Projective.Point.toAffineAddEquiv (W:=curve c)).toEquiv.trans (rationalEquiv c)),
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype (On c)]
  exact Nat.add_comm ..

theorem table : (List.ofFn (fun c : Fin 5=>trace c))=[0,-3,-2,-2,-3] := by decide +kernel

theorem zero_iff : ∀c : Scalar,trace c=0 ↔ c=0 := by decide +kernel

end PhysicalPnp.WiringCurve.Five
