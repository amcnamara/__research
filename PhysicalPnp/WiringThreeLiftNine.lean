import PhysicalPnp.WiringThreeLift
import PhysicalPnp.WiringNinePhase
import PhysicalPnp.WiringResidue
import Mathlib.Algebra.Field.ZMod

/-! All mod-three solutions on the negative six-lane circuit have a
nonzero sum of correction right sides when the cell count is coprime to
three. The obstruction uses the actual signed integer row defects. -/
namespace PhysicalPnp.WiringThreeLift.Nine

open SharingCircle (Order Triple rot)
open WiringCrossingDefect (lane)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def unitRow (ns : List V) : Row V := ⟨ns.map (fun i=>(i,1)),1⟩
def ofPorts (cs : List (List V)) := cs.map unitRow

theorem unit_eval [Ring R] (ns : List V) (a : V→R) : linear (unitRow ns).terms a=(ns.map a).sum := by
  induction ns with
  | nil=>rfl
  | cons i ns ih=>simpa only [unitRow,List.map_cons,linear,Int.cast_one,one_mul,List.sum_cons] using congrArg (a i+·) ih

theorem ports_iff [Ring R] (cs : List (List V)) (a : V→R) :
    Holds (ofPorts cs) a ↔ ∀c∈cs,(c.map a).sum=1 := by
  simp only [Holds,ofPorts,List.forall_mem_map,unit_eval]
  change (∀c∈cs,(c.map a).sum=((1:ℤ):R)) ↔ _
  simp

def junctionRows (W : WiringResidue.Wiring V) := ofPorts (W.map Triple.sites)

theorem junction_iff [Ring R] (W : WiringResidue.Wiring V) (a : V→R) :
    Holds (junctionRows W) a ↔ ∀t∈W,a t.a+a t.b+a t.c=1 := by
  simp only [junctionRows,ports_iff,List.forall_mem_map,Triple.sites,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,add_assoc]

def station (e σ : Order n) (i : Fin n) := unitRow [i,e i,σ i]
def stationRows (e σ : Order n) := List.ofFn (station e σ)

theorem station_eval [Ring R] (e σ : Order n) (i : Fin n) (x : Fin n→R) :
    linear (station e σ i).terms x=x i+x (e i)+x (σ i) := by simp [station,unit_eval,add_assoc]

theorem station_iff [Ring R] (e σ : Order n) (a : Fin n→R) :
    Holds (stationRows e σ) a ↔ WiringNinePhase.Affine R e σ a := by
  simp only [Holds,stationRows,List.mem_ofFn,Set.mem_range,forall_exists_index]
  constructor
  · intro ok i;simpa [station_eval,station,unitRow,linear,add_assoc] using ok _ i rfl
  · rintro ok _ i rfl; simpa [station_eval,station,unitRow,linear,add_assoc] using ok i

/-- Integer correction RHS at a specified physical data junction. -/
def carry (e σ : Order n) (a : Fin n→ZMod 3) (i : Fin n) : ℤ := (correction (station e σ i) a).rhs

theorem carry_exact (e σ : Order n) (a : Fin n→ZMod 3)
    (base : WiringNinePhase.Affine (ZMod 3) e σ a) (i : Fin n) :
    3*carry e σ a i=1-(digit (a i)+digit (a (e i))+digit (a (σ i))) := by
  have legal := (station_iff e σ a).mpr base
  have div := defect_divisible (station e σ i) a (legal _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  unfold carry correction defect
  unfold defect at div
  rw [station_eval] at div ⊢
  change (3:ℤ)∣1-(digit (a i)+digit (a (e i))+digit (a (σ i))) at div
  change 3*((1-(digit (a i)+digit (a (e i))+digit (a (σ i))))/3)=_
  omega

private theorem cancel_three (A B : ℤ) :
    3*(A:ZMod 9)=3*(B:ZMod 9) ↔ (A:ZMod 3)=(B:ZMod 3) := by
  have factor (k : ℤ) : 3*(k:ZMod 9)=((3*k:ℤ):ZMod 9) := by norm_num
  rw [factor,factor,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num
  omega

/-- Every fixed low solution yields the same scalar obstruction in the
correction system. Only its row carry vector changes with the chosen seed. -/
theorem carry_sum (down : Order m) (mask : Fin m→Bool) (a : Fin (m*6)→ZMod 3)
    (base : WiringNinePhase.Affine (ZMod 3) (rot _) (WiringNinePhase.wires down mask false) a) :
    (∑i,(carry (rot _) (WiringNinePhase.wires down mask false) a i:ZMod 3))=(m:ZMod 3) := by
  let e := rot (m*6)
  let σ := WiringNinePhase.wires down mask false
  let w (i : Fin (m*6)) := WiringNinePhase.weight (lane i)
  let c := carry e σ a
  let x (i : Fin (m*6)) : ZMod 9 := (digit (a i):ZMod 9)
  have low_weight : ∀l, WiringNinePhase.weight l*3=3 := by decide +kernel
  have one (i : Fin (m*6)) : (3:ZMod 9)*(c i:ZMod 9)=1-(x i+x (e i)+x (σ i)) := by
    simpa only [c,x,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_one,Int.cast_add] using
      congrArg (fun z:ℤ=>(z:ZMod 9)) (carry_exact e σ a base i)
  have weighted (i : Fin (m*6)) :
      (3:ZMod 9)*(c i:ZMod 9)=w i*(1-(x i+x (e i)+x (σ i))) := by
    rw [←one,←mul_assoc,low_weight (lane i)]
  have sum9 : (3:ZMod 9)*((∑i,c i : ℤ):ZMod 9)=3*(m:ZMod 9) := by
    simp only [Int.cast_sum,Finset.mul_sum,weighted,mul_sub,mul_one,Finset.sum_sub_distrib]
    change (∑i,WiringNinePhase.weight (lane i))- _=_
    rw [WiringNinePhase.sum_weights,WiringNinePhase.sum_left,sub_zero]
  have reduced := (cancel_three (∑i,c i) (m:ℤ)).mp (by simpa only [Int.cast_natCast] using sum9)
  simpa only [c,e,σ,Int.cast_sum,Int.cast_natCast] using reduced

theorem correction_balance (e σ : Order n) (a t : Fin n→ZMod 3)
    (ok : Holds (residual (stationRows e σ) a) t) : (∑i,(carry e σ a i:ZMod 3))=0 := by
  have row (i : Fin n) : t i+t (e i)+t (σ i)=(carry e σ a i:ZMod 3) := by
    have atSite := ok (correction (station e σ i) a) (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩))
    change linear (station e σ i).terms t=_ at atSite
    simpa only [station_eval] using atSite
  calc
    _ = (∑i,t i)+(∑i,t i)+(∑i,t i) := by
      simp only [←row,Finset.sum_add_distrib,Equiv.sum_comp e t,Equiv.sum_comp σ t]
    _ = 3*(∑i,t i) := by ring
    _ = 0 := by rw [show (3:ZMod 3)=0 from rfl,zero_mul]

theorem correction_impossible (down : Order m) (mask : Fin m→Bool) (outside : ¬3∣m)
    (a : Fin (m*6)→ZMod 3)
    (base : WiringNinePhase.Affine (ZMod 3) (rot _) (WiringNinePhase.wires down mask false) a) :
    ¬∃ t : Fin (m*6)→ZMod 3,Holds (residual (stationRows (rot _) (WiringNinePhase.wires down mask false)) a) t := by
  rintro ⟨t,ok⟩
  have zero:=correction_balance _ _ a t ok
  rw [carry_sum down mask a base] at zero
  exact outside ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero)

theorem populated_obstruction (down : Order m) (mask : Fin m→Bool) (outside : ¬3∣m) :
    let rs := stationRows (rot _) (WiringNinePhase.wires down mask false)
    (∃a : Fin (m*6)→ZMod 3,Holds rs a) ∧
      ∀ a : Fin (m*6)→ZMod 3,Holds rs a → ¬∃t : Fin (m*6)→ZMod 3,Holds (residual rs a) t := by
  obtain ⟨a,ha⟩ := WiringNinePhase.every_field (ZMod 3) down mask
  exact ⟨⟨a,(station_iff ..).mpr ha⟩, fun b hb=>correction_impossible down mask outside b ((station_iff ..).mp hb)⟩

end PhysicalPnp.WiringThreeLift.Nine
