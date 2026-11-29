import Std.Tactic

/-! Coefficients of the finite sum-of-squares comparison of equal and independent questions.
The coefficient uses ordered inner products, so an off-diagonal product occurs twice. -/
namespace ThreeDevice.Variance

def independent (devices choices : Int) (sameParty sameDraw : Bool) : Int :=
  if sameParty then (if sameDraw then (devices-1)*choices else 0) else -1

def equalScaled (devices choices : Int) (sameParty sameDraw : Bool) : Int :=
  if sameDraw then (if sameParty then (devices-1)*choices else -choices) else 0

def clique (size : Int) (same : Bool) : Int := if same then size-1 else -1

/-- The two sums of squares have the same ordered Gram coefficients as the comparison gap. -/
theorem variance_gram_coefficient (devices choices : Int) (sameParty sameDraw : Bool) :
    devices * independent devices choices sameParty sameDraw -
      (devices-1) * equalScaled devices choices sameParty sameDraw =
      clique devices sameParty + (devices-1)*clique choices sameDraw := by
  cases sameParty <;> cases sameDraw <;>
    simp [independent, equalScaled, clique, Int.sub_mul, Int.mul_sub, Int.mul_neg] <;> omega

#print axioms variance_gram_coefficient
end ThreeDevice.Variance

