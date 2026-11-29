import RobustOldThermalTables
import FiniteRootOverhead
import RobustThermalSecant

/-! Combine the clause-private tilt with a separate high moment on original loss. -/
namespace RobustLift.Positive
open RobustLift

/-- The local comparison changes the gate weights, and the second comparison charges
the high moment only on the retained old-variable list. Both are homogeneous integers. -/
theorem collect_old_moment (xs : List α) (w f : α → Nat)
    (warm cold step extra scale perturb k m j : Nat) (zp : 0<total w xs)
    (localTilt : warm*total w xs*scale^k ≤ (cold*step)*total (fun x => w x*f x) xs*perturb^k)
    (oldTilt : scale^m*total (fun x => w x*f x^(j+1)) xs ≤ total w xs*extra*perturb^m) :
    scale^(k*(j+1)+m)*warm^(j+1)≤(cold*step)^(j+1)*extra*perturb^(k*(j+1)+m) := by
  let z := total w xs
  let first := total (fun x => w x*f x) xs
  let high := total (fun x => w x*f x^(j+1)) xs
  let base := cold*step
  change warm*z*scale^k≤base*first*perturb^k at localTilt
  change scale^m*high≤z*extra*perturb^m at oldTilt
  have pmean : first^(j+1)≤z^j*high := RobustLift.Dyadic.power_mean xs w f j
  have lifted := Nat.pow_le_pow_left localTilt (j+1)
  simp only [Nat.mul_pow,←Nat.pow_mul] at lifted
  change scale^(k*(j+1)+m)*warm^(j+1)≤base^(j+1)*extra*perturb^(k*(j+1)+m)
  apply Nat.le_of_mul_le_mul_left (c := z^(j+1)) _ (Nat.pow_pos zp)
  calc
    _ = scale^m*(warm^(j+1)*z^(j+1)*scale^(k*(j+1))) := by rw [Nat.pow_add scale (k*(j+1)) m]; ac_rfl
    _ ≤ scale^m*(base^(j+1)*first^(j+1)*perturb^(k*(j+1))) := Nat.mul_le_mul_left _ lifted
    _ ≤ scale^m*(base^(j+1)*(z^j*high)*perturb^(k*(j+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pmean))
    _ = (base^(j+1)*z^j*perturb^(k*(j+1)))*(scale^m*high) := by ac_rfl
    _ ≤ (base^(j+1)*z^j*perturb^(k*(j+1)))*(z*extra*perturb^m) := Nat.mul_le_mul_left _ oldTilt
    _ = _ := by rw [Nat.pow_add perturb (k*(j+1)) m,Nat.pow_succ z]; ac_rfl

/-- If multiplying two positive-denominator ratios gives a bound, remove the denominator
after using its separately certified power envelope. -/
private theorem transfer_charge {s t a b q k y : Nat} (sp : 0<s)
    (cost : s^k*a≤b*t^k) (cap : t^q≤y*s^q) :
    a^q≤b^q*y^k := by
  have h := Nat.pow_le_pow_left cost q
  rw [Nat.mul_pow,Nat.mul_pow] at h
  have powers (v : Nat) : (v^k)^q=(v^q)^k := by rw [←Nat.pow_mul,Nat.mul_comm k,Nat.pow_mul]
  rw [powers s,powers t] at h
  have ec := Nat.pow_le_pow_left cap k
  rw [Nat.mul_pow] at ec
  apply Nat.le_of_mul_le_mul_left (c := (s^q)^k) _ (Nat.pow_pos (Nat.pow_pos sp))
  calc
    _ ≤ b^q*(t^q)^k := h
    _ ≤ b^q*(y^k*(s^q)^k) := Nat.mul_le_mul_left _ ec
    _ = _ := by ac_rfl

private theorem half_geometric (n v : Nat) (cap : 2*n≤v) (vp : 0<v) : (v+1)^n≤2*v^n := by
  have h := Native.geometric_bound v 1 n (by simpa only [Nat.mul_one] using (by omega : n≤v))
  rw [Nat.mul_one,Nat.pow_succ] at h
  apply Nat.le_of_mul_le_mul_left (c := v) _ vp
  calc
    _ ≤ (2*(v-n))*(v+1)^n := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((v+1)^n*(v-n)) := by ac_rfl
    _ ≤ 2*(v^n*v) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

private theorem minimum_charge (m v : Nat) (vm : v≤m) :
    (2^(m-v)*5^v)^1491*2^m≤(2^(6*m+8*v))^249 := by
  have five : (5^v)^1491≤2^(3479*v) := by
    calc
      _ = ((5^3)^497)^v := by simp only [←Nat.pow_mul]; congr 1; omega
      _ ≤ ((2^7)^497)^v := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 5^3≤2^7) _) _
      _ = _ := by simp only [←Nat.pow_mul]
  calc
    _ = (2^((m-v)*1491)*(5^v)^1491)*2^m := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ (2^((m-v)*1491)*2^(3479*v))*2^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ five)
    _ ≤ _ := by
      rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide); omega

/-- Cancel the finite geometric error at the minimum-loss subcube and recover the explicit
1491st-power certificate used by the registered mean transfer. -/
theorem calibrate_1491 (warm cold ground m v : Nat) (vm : v≤m)
    (bound : (2^480)^(1495*m)*warm^249 ≤
      ((2^ground*cold)^249*(2^(m-v)*5^v))*(2^480+1)^(1495*m)) :
    warm^1491 ≤ 2^(1491*ground+6*m+8*v)*cold^1491 := by
  let scale := 2^480
  let base := 2^ground*cold
  let count := 2^(m-v)*5^v
  have cost : (scale^1495)^m*warm^249 ≤ (base^249*count)*((scale+1)^1495)^m := by
    rw [←Nat.pow_mul scale 1495 m,←Nat.pow_mul (scale+1) 1495 m]; exact bound
  have cap : ((scale+1)^1495)^1491≤2*(scale^1495)^1491 := by
    rw [←Nat.pow_mul (scale+1) 1495 1491,←Nat.pow_mul scale 1495 1491]
    apply half_geometric <;> decide
  have h := transfer_charge (s := scale^1495) (sp := Nat.pow_pos (by decide)) cost cap
  have countCap : count^1491*2^m ≤ (2^(6*m+8*v))^249 := minimum_charge m v vm
  apply Nat.le_of_not_gt; intro bad
  have opposed := Nat.pow_lt_pow_left bad (by decide : 249≠0)
  apply Nat.not_lt_of_ge _ opposed
  calc
    (warm^1491)^249 = (warm^249)^1491 := by rw [←Nat.pow_mul,←Nat.pow_mul]
    _ ≤ (base^249*count)^1491*2^m := h
    _ = (base^249)^1491*(count^1491*2^m) := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (base^249)^1491*(2^(6*m+8*v))^249 := Nat.mul_le_mul_left _ countCap
    _ = _ := by
      change ((2^ground*cold)^249)^1491*(2^(6*m+8*v))^249=_
      rw [show ((2^ground*cold)^249)^1491=((2^ground*cold)^1491)^249 by
        rw [←Nat.pow_mul,←Nat.pow_mul],←Nat.mul_pow,Nat.mul_pow (2^ground) cold]
      congr 1
      rw [←Nat.pow_mul,show ground*1491=1491*ground by omega,
          Nat.pow_add 2 (1491*ground+6*m),Nat.pow_add 2 (1491*ground),Nat.pow_add 2 (6*m)]
      ac_rfl

/-- The numerical tolerance follows from the two literal row-size bounds. This is the
integer numerator test for (3m+4v)/(1491s) + 2^(-126) < 2^(-22). -/
theorem registered_midpoint (m v gates rows : Nat) (nonempty : 0<rows)
    (size : 4240*gates≤rows) (positives : 2*m+3*v≤gates) :
    2^22*((3*m+4*v)*2^126+1491*rows)<1491*rows*2^126 := by omega

theorem numbered_mean_of_original_budget (gap : MGGGap) (F : Formula n) (c : Colors n)
    (print : FiveRow.Printer) (v : Nat) (hn : 0<n) (vn : v≤n)
    (subcubeBound :
      let a := Native.bad (Native.activityTable print)
      let b := Native.good (Native.activityTable print)
      let h := 4*(gates F).length+2*v
      (2^480)^(1495*n)*(centeredSum F (2*a) b)^249≤
        ((2^h*centeredSum F a b)^249*(2^(n-v)*5^v))*(2^480+1)^(1495*n)) :
    let h := 4*(gates F).length+2*v
    let mass := Native.numberedMass F c print
    (1491*2^125)*Native.weightedLoss F c mass ≤
      ((1491*h+6*n+8*v)*2^125+(cleanRows F c).length*1491)*
        total (fun xs => mass (unpack xs)) (cube (width F c)) := by
  dsimp only
  apply Native.numbered_mean_of_gate_ratio gap F c print hn
  exact calibrate_1491 _ _ _ _ _ vn subcubeBound

end RobustLift.Positive
