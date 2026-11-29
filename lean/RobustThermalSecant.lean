import DyadicThermalMean
import FiniteRootOverhead
import RobustIntactReference

/-! A finite dyadic secant on the true, fully summed numbered physical law. -/
namespace RobustLift.Positive.Native
open RobustLift

private theorem powers_comm (a m n : Nat) : (a^m)^n=(a^n)^m := by
  rw [←Nat.pow_mul,Nat.mul_comm m,Nat.pow_mul]

/-- Transfer an intact two-temperature certificate through the full positive partition envelope. -/
theorem ratio_transfer {cold warm intact tilted u v rows q d p : Nat}
    (vp : 0<v) (lower : intact≤cold) (upper : v^rows*warm≤tilted*(v+u)^rows)
    (root : (v+u)^q≤2*v^q) (certificate : tilted^d≤2^p*intact^d) :
    warm^(d*q)≤2^(p*q+rows*d)*cold^(d*q) := by
  have high := Nat.pow_le_pow_left upper q
  rw [Nat.mul_pow,Nat.mul_pow,powers_comm v rows,powers_comm (v+u) rows] at high
  have bound := Nat.pow_le_pow_left root rows
  rw [Nat.mul_pow] at bound
  have first : warm^q ≤ 2^rows*tilted^q := by
    apply Nat.le_of_mul_le_mul_left (c := (v^q)^rows) _ (Nat.pow_pos (Nat.pow_pos vp))
    calc
      _ ≤ tilted^q*((v+u)^q)^rows := high
      _ ≤ tilted^q*(2^rows*(v^q)^rows) := Nat.mul_le_mul_left _ bound
      _ = _ := by ac_rfl
  have enlarged := Nat.le_trans certificate (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower d))
  calc
    warm^(d*q) = (warm^q)^d := by rw [Nat.mul_comm d,Nat.pow_mul]
    _ ≤ (2^rows*tilted^q)^d := Nat.pow_le_pow_left first d
    _ = 2^(rows*d)*(tilted^d)^q := by rw [Nat.mul_pow,←Nat.pow_mul,powers_comm tilted]
    _ ≤ 2^(rows*d)*(2^p*cold^d)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left enlarged q)
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_add]; ac_rfl

theorem tilt_identity (F : Formula n) (c : Colors n) (a b : Nat) :
    total (fun xs => rawMass F c a b (unpack xs)*2^(H F c (unpack xs))) (cube (width F c))=
      rawPartition F c (2*a) b := by
  apply total_congr; intro x _
  simp only [rawMass,homogeneous,Nat.mul_pow]; ac_rfl

def weightedLoss (F : Formula n) (c : Colors n) (w : Raw → Nat) :=
  total (fun xs => w (unpack xs)*H F c (unpack xs)) (cube (width F c))

theorem raw_mean_of_clean_ratio (gap : MGGGap) (F : Formula n) (c : Colors n) (print : FiveRow.Printer)
    (d p : Nat)
    (certificate :
      (sliceMass F c (zeroMask F c) (rawMass F c (2*bad (activityTable print)) (good (activityTable print))))^d ≤
      2^p*(sliceMass F c (zeroMask F c) (rawMass F c (bad (activityTable print)) (good (activityTable print))))^d) :
    let a := bad (activityTable print)
    let b := good (activityTable print)
    (d*2^125)*weightedLoss F c (rawMass F c a b) ≤
      (p*2^125+(cleanRows F c).length*d)*rawPartition F c a b := by
  let a := bad (activityTable print)
  let b := good (activityTable print)
  let v := 25*2^125
  have odds : 2^252*a<b := (FiveRow.Thermal.coldParityOrbit print).1
  have le : 2*a≤b := by
    have h := Nat.mul_le_mul_right a (by decide : 2≤2^252)
    omega
  have small : a≤b := by omega
  have cold := (partition_comparison gap F c a b 1 (2^126) small (by omega) (by decide) (by decide)
    (by simpa only [Nat.one_pow,Nat.mul_one,Nat.mul_comm a,←Nat.pow_mul] using Nat.le_of_lt odds)).1
  have warm := (partition_comparison gap F c (2*a) b 17 v le (by omega) (by decide) (by decide)
    (doubled_root print)).2
  have root : (v+17)^(2^125)≤2*v^(2^125) := by dsimp only [v]; exact root_envelope
  have budget := ratio_transfer (cold := rawPartition F c a b) (warm := rawPartition F c (2*a) b)
    (intact := sliceMass F c (zeroMask F c) (rawMass F c a b))
    (tilted := sliceMass F c (zeroMask F c) (rawMass F c (2*a) b))
    (rows := (cleanRows F c).length) (q := 2^125) (p := p) (d := d) (v := v) (u := 17)
    (by decide) cold warm root certificate
  dsimp only
  apply RobustLift.Dyadic.mean_of_ratio (cube (width F c)) (fun xs => rawMass F c a b (unpack xs))
    (fun xs => H F c (unpack xs))
  rw [tilt_identity]
  exact budget

private theorem mass_eq (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :
    numberedMass F c d w = 2^(4*(rows F c).length+1) *
      rawMass F c (bad (activityTable d)) (good (activityTable d)) w := by
  rw [numberedMass,numbered_anchor_eq,numbered_anchor_eq]
  change nativeMass F c d w=_
  rw [native_mass,orbit_length]

/-- An upper certificate for the original centered gate pressures bounds the mean under both
literal numbered microscopic printers. The denominator in the normalized row mean also contains
the total number of parity rows. -/
theorem numbered_mean_of_gate_ratio (gap : MGGGap) (F : Formula n) (c : Colors n) (print : FiveRow.Printer)
    (hn : 0<n) (d p : Nat)
    (certificate :
      (centeredSum F (2*bad (activityTable print)) (good (activityTable print)))^d ≤
      2^p*(centeredSum F (bad (activityTable print)) (good (activityTable print)))^d) :
    let mass := numberedMass F c print
    (d*2^125)*weightedLoss F c mass ≤ (p*2^125+(cleanRows F c).length*d)*
      total (fun xs => mass (unpack xs)) (cube (width F c)) := by
  let a := bad (activityTable print)
  let b := good (activityTable print)
  let k := 2^(4*(rows F c).length+1)
  have full := raw_mean_of_clean_ratio gap F c print d p (by
    rw [centered_intact_partition F c _ _ hn,centered_intact_partition F c _ _ hn]
    let factor := 2*cleanPower F c b*residualCount F c
    change (factor*centeredSum F (2*a) b)^d≤2^p*(factor*centeredSum F a b)^d
    rw [Nat.mul_pow factor (centeredSum F (2*a) b),Nat.mul_pow factor (centeredSum F a b)]
    calc
      _ ≤ factor^d*(2^p*(centeredSum F a b)^d) :=
        Nat.mul_le_mul_left _ certificate
      _ = _ := by ac_rfl)
  have sums : total (fun xs => numberedMass F c print (unpack xs)) (cube (width F c))=
      k*rawPartition F c a b := by simp only [mass_eq,total_mul]; rfl
  have moment : weightedLoss F c (numberedMass F c print)=k*weightedLoss F c (rawMass F c a b) := by
    simp only [weightedLoss,mass_eq,Nat.mul_assoc,total_mul]; rfl
  dsimp only
  rw [sums,moment]
  calc
    _=k*((d*2^125)*weightedLoss F c (rawMass F c a b)) := by ac_rfl
    _≤k*((p*2^125+(cleanRows F c).length*d)*rawPartition F c a b) := Nat.mul_le_mul_left _ full
    _=_ := by ac_rfl

end RobustLift.Positive.Native
