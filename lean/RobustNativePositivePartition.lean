import RobustPositivePartition
import FiveRowPartition

/-! Compose the four actual forbidden-corner clauses with both literal thermal reprints. -/
namespace RobustLift.Positive.Native
open RobustLift
open IndependentBlockSum (product)

def forbidden (p : Bool) : List Nat := if p then [1,2,4,7] else [0,3,5,6]

def clause (sites : Triple Nat) (j : Nat) : FiveRow.Row Nat :=
  ⟨⟨sites.1,j.testBit 0⟩,⟨sites.2.1,j.testBit 1⟩,⟨sites.2.2,j.testBit 2⟩⟩

def orbit (r : Signed) := (forbidden (parity r.neg)).map (clause r.names)
def orClauses (rs : List Signed) := rs.flatMap orbit
def bad (h : Nat → Nat) := h 0*(h 2)^3
def good (h : Nat → Nat) := (h 1)^3*h 3

theorem orbit_length (rs : List Signed) : (orClauses rs).length=4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have four : (orbit r).length=4 := by cases hp : parity r.neg <;> simp [orbit,forbidden,hp]
    change (orbit r++orClauses rs).length=_
    rw [List.length_append,four,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private def count (x y z : Bool) (t : Nat) :=
  let b := bits3 t
  (x ^^ b.1).toNat+(y ^^ b.2.1).toNat+(z ^^ b.2.2).toNat

private theorem table (h : Nat → Nat) (x y z p : Bool) :
    product ((forbidden p).map (fun t => h (count x y z t))) =
      if (parity (x,y,z)==p) then bad h else good h := by
  have b0 : bits3 0=(false,false,false) := rfl
  have b1 : bits3 1=(true,false,false) := rfl
  have b2 : bits3 2=(false,true,false) := rfl
  have b3 : bits3 3=(true,true,false) := rfl
  have b4 : bits3 4=(false,false,true) := rfl
  have b5 : bits3 5=(true,false,true) := rfl
  have b6 : bits3 6=(false,true,true) := rfl
  have b7 : bits3 7=(true,true,true) := rfl
  cases x <;> cases y <;> cases z <;> cases p <;>
    simp [forbidden,product,count,b0,b1,b2,b3,b4,b5,b6,b7,parity,bad,good,Nat.pow_succ] <;> ac_rfl

theorem orbit_weights (h : Nat → Nat) (w : Raw) (r : Signed) :
    product ((orbit r).map (fun c => h (FiveRow.Thermal.trueCount c w))) =
      if wrong w r then bad h else good h := by
  have literal (x b : Bool) : (if b then !x else x)=(x ^^ b) := by cases x <;> cases b <;> rfl
  have eq : (parity (triple w r.names)==parity r.neg) = wrong w r :=
    (by decide : ∀ a b c d e f : Bool, ((parity (a,b,c))==(parity (d,e,f))) =
        !(parity (a ^^ d,b ^^ e,c ^^ f)))
      (w r.names.1) (w r.names.2.1) (w r.names.2.2) r.neg.1 r.neg.2.1 r.neg.2.2
  simpa only [orbit,List.map_map,Function.comp_def,clause,FiveRow.Thermal.trueCount,
    FiveRow.Literal.truth,literal,count,bits3,←eq,triple] using
    table h (w r.names.1) (w r.names.2.1) (w r.names.2.2) (parity r.neg)

private theorem product_append (xs ys : List Nat) : product (xs++ys)=product xs*product ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product,ih,Nat.mul_assoc]

private theorem prod_scale (xs : List α) (w : α → Nat) (m : Nat) :
    product (xs.map fun x => m*w x)=m^xs.length*product (xs.map w) := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp only [List.map_cons,product,ih,List.length_cons,Nat.pow_succ]; ac_rfl

theorem all_orbits (h : Nat → Nat) (w : Raw) (rs : List Signed) :
    product ((orClauses rs).map (fun c => h (FiveRow.Thermal.trueCount c w))) =
      homogeneous (bad h) (good h) rs.length (total (fun r => (wrong w r).toNat) rs) := by
  induction rs with
  | nil => simp [orClauses,product,homogeneous,total]
  | cons r rs ih =>
    have bound := total_le rs (fun r => (wrong w r).toNat) (fun _ => 1) (by
      intro q _; change (wrong w q).toNat≤1; cases wrong w q <;> decide)
    rw [total_const,Nat.one_mul] at bound
    change product (((orbit r)++orClauses rs).map _) = _
    rw [List.map_append,product_append,orbit_weights,ih]
    simp only [homogeneous,List.length_cons,total]
    cases v : wrong w r with
    | false =>
      simp only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.zero_add]
      rw [show rs.length+1-total (fun r => (wrong w r).toNat) rs=
          (rs.length-total (fun r => (wrong w r).toNat) rs)+1 by omega,Nat.pow_succ]
      ac_rfl
    | true =>
      simp only [if_true,Bool.toNat_true,Nat.one_add,Nat.succ_sub_succ_eq_sub,Nat.pow_succ]
      ac_rfl

private theorem index_list (xs : List α) : (List.finRange xs.length).map xs.get=xs := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

def fixedAnchor (d : FiveRow.Printer) (rs : List Signed) (w : Raw) (root : Bool) :=
  let cs := orClauses rs
  ((IndependentBlockSum.tuples (fun _ => FiveRow.Thermal.sections d) (List.finRange cs.length)).map
    (fun v => FiveRow.Thermal.rowsWeight 1 (2^256) (FiveRow.extend w root (FiveRow.Thermal.readTuple v))
      (FiveRow.printed d cs.get))).sum

def activityTable (d : FiveRow.Printer) := FiveRow.Thermal.H 1 (2^256) d

/-- Each literal clause contributes its pad factor two; either anchor has the same mass. -/
theorem fixed_anchor_mass (d : FiveRow.Printer) (rs : List Signed) (w : Raw) (root : Bool) :
    fixedAnchor d rs w root =
      2^(orClauses rs).length * homogeneous (bad (activityTable d)) (good (activityTable d))
        rs.length (total (fun r => (wrong w r).toNat) rs) := by
  let cs := orClauses rs
  unfold fixedAnchor
  rw [FiveRow.Thermal.printedPartition]
  have flat := congrArg (List.map (fun q => 2*activityTable d (FiveRow.Thermal.trueCount q w))) (index_list cs)
  simp only [List.map_map,Function.comp_def] at flat
  change product ((List.finRange cs.length).map (fun i => 2*activityTable d
    (FiveRow.Thermal.trueCount (cs.get i) w)))=_
  rw [flat,prod_scale,all_orbits]

def nativeMass (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :=
  fixedAnchor d (rows F c) w false + fixedAnchor d (rows F c) w true

theorem native_mass (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :
    nativeMass F c d w = 2^((orClauses (rows F c)).length+1) *
      rawMass F c (bad (activityTable d)) (good (activityTable d)) w := by
  rw [nativeMass,fixed_anchor_mass,fixed_anchor_mass,Nat.pow_succ]
  change _=(_*2)*_
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]; rfl

theorem native_partition_comparison (gap : MGGGap) (F : Formula n) (c : Colors n) (d : FiveRow.Printer)
    (u v : Nat) (uv : u≤v) (vp : 0<v)
    (root : bad (activityTable d)*v^2≤good (activityTable d)*u^2) :
    let intact := sliceMass F c (zeroMask F c) (nativeMass F c d)
    let all := total (fun xs => nativeMass F c d (unpack xs)) (cube (width F c))
    intact≤all ∧ v^(cleanRows F c).length*all ≤ intact*(v+u)^(cleanRows F c).length := by
  let a := bad (activityTable d)
  let b := good (activityTable d)
  let K := 2^((orClauses (rows F c)).length+1)
  have odds : 2^252*a<b := (FiveRow.Thermal.coldParityOrbit d).1
  have ab : a≤b := by have := Nat.le_mul_of_pos_left a (by decide : 0<2^252); omega
  have bp : 0<b := by omega
  have bound := partition_comparison gap F c a b u v ab bp uv vp root
  have slice : sliceMass F c (zeroMask F c) (nativeMass F c d)=K*sliceMass F c (zeroMask F c) (rawMass F c a b) := by
    unfold sliceMass
    rw [←total_mul]
    apply total_congr; intro xs _
    split <;> simp only [native_mass,Nat.mul_zero,K,a,b]
  have full : total (fun xs => nativeMass F c d (unpack xs)) (cube (width F c))=K*rawPartition F c a b := by
    unfold rawPartition
    rw [←total_mul]
    exact total_congr _ _ _ (fun _ _ => native_mass _ _ _ _)
  dsimp only
  rw [slice,full]
  refine ⟨Nat.mul_le_mul_left _ bound.1,?_⟩
  calc
    _=K*(v^_*rawPartition F c a b) := by ac_rfl
    _≤K*(_*_) := Nat.mul_le_mul_left _ bound.2
    _=_ := by ac_rfl

/-- At the registered temperature both printers admit the explicit upper root 2⁻¹²⁶. -/
theorem native_cold_cap (gap : MGGGap) (F : Formula n) (c : Colors n) (d : FiveRow.Printer) :
    let intact := sliceMass F c (zeroMask F c) (nativeMass F c d)
    let all := total (fun xs => nativeMass F c d (unpack xs)) (cube (width F c))
    intact≤all ∧ (2^126)^(cleanRows F c).length*all≤intact*(2^126+1)^(cleanRows F c).length := by
  apply native_partition_comparison gap F c d 1 (2^126) (by decide) (by decide)
  have h := (FiveRow.Thermal.coldParityOrbit d).1
  simpa only [Nat.one_pow,Nat.mul_one,Nat.mul_comm (bad _),←Nat.pow_mul]
    using (show (2^126)^2*bad (activityTable d)≤good (activityTable d) from Nat.le_of_lt h)

end RobustLift.Positive.Native
