import MGGWireRayleigh
import RobustNumberedMinimumInterval

/-! The spectral input to the numbered minimum interval in its published quadratic normalization. -/
namespace RobustLift.Positive

theorem numbered_interval_of_afp (radius : MGG.AFPSquaredRadius) (F : Formula n) (c : Colors n)
    (d : FiveRow.Printer) (x0 : Nat → Bool) (hn : 0<n) (minimum : ∀ x, oldLoss F x0≤oldLoss F x) :
    let v := oldLoss F x0
    let h := 4*(gates F).length+2*v
    let s := (rows F c).length
    let mass := Native.numberedMass F c d
    let z := total (fun xs => mass (unpack xs)) (cube (width F c))
    let e := Native.weightedLoss F c mass
    0<s ∧ 0<z ∧ h*z≤e ∧
      (1491*2^125)*e≤((1491*h+6*n+8*v)*2^125+1491*s)*z ∧
      2^22*((3*n+4*v)*2^126+1491*s)<1491*s*2^126 :=
  numbered_minimum_interval (MGG.gap_of_afp radius) F c d x0 hn minimum

end RobustLift.Positive
