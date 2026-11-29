import RobustIntactPartition
import RobustNativeNumbering

/-! The absolute residual count and the freely summed common reference on the numbered physical prints. -/
namespace RobustLift.Positive
open RobustLift
open IndependentBlockSum (product)

theorem cube_length (n : Nat) : (cube n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cube,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

private theorem product_constant (ks : List α) (b : Nat) : product (ks.map (fun _ => b))=b^ks.length := by
  induction ks with
  | nil => simp [product]
  | cons k ks ih => simp [product,ih,Nat.pow_succ,Nat.mul_comm]

theorem clean_cardinality (F : Formula n) (c : Colors n) :
    sliceMass F c (zeroMask F c) (fun _ => 1)=
      2^((wires F).length+6*(gates F).length)*residualCount F c := by
  have unit (e : Bool) : gatePolynomial 1 1 e=64 := by cases e <;> decide
  have cond : rawMass F c 1 1=(fun _ => 1) := by funext x; simp [rawMass,homogeneous]
  have factor (v : WireValues n) : gateFactors F 1 1 v=64^(gates F).length := by
    simp only [gateFactors,unit,product_constant]
  have eq := intact_partition F c 1 1
  simp only [cond,cleanPower,Nat.one_pow,Nat.one_mul,factor,total_const,wireWords,cube_length] at eq
  rw [eq,Nat.pow_add,Nat.pow_mul]
  change _=(2^_*64^_)*_
  ac_rfl

def flipWires (ws : List Bool) := ws.map Bool.not

theorem flip_read (F : Formula n) (ws : List Bool) (wm : ws ∈ wireWords F) (k : Wire n) (hk : k ∈ wires F) :
    readWires F (flipWires ws) k = !(readWires F ws k) := by
  have size := (cube_mem ..).mp wm
  have eq1 := tabulate_lookup false (wires F) ws (wires_nodup F) size
  have eq2 := tabulate_lookup false (wires F) (flipWires ws) (wires_nodup F) (by simp [flipWires,size])
  have eq3 := congrArg (List.map Bool.not) eq1
  simp only [List.map_map,Function.comp_def] at eq3
  exact List.map_inj_left.mp (eq2.trans eq3.symm) k hk

private theorem in_wires (F : Formula n) (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) : label F (g,m) ∈ wires F :=
  (mem_firsts ..).mpr (List.mem_map.mpr ⟨(g,m),occ_mem F g hg m,rfl⟩)

theorem has_reference (F : Formula n) (hn : 0<n) : Wire.zero ∈ wires F := by
  let i : Fin n := ⟨0,hn⟩
  have hg : (i,4) ∈ gates F := List.mem_flatMap.mpr ⟨i,fin_mem i,List.mem_map.mpr
    ⟨4,by simp [nodes],rfl⟩⟩
  exact in_wires F (i,4) hg 0

private theorem flip_factor (F : Formula n) (a b : Nat) (ws : List Bool) (wm : ws ∈ wireWords F) :
    gateFactors F a b (readWires F (flipWires ws))=gateFactors F a b (readWires F ws) := by
  apply congrArg product; apply List.map_congr_left
  intro g hg
  have valid (m : Fin 6) := in_wires F g hg m
  have same (k : Wire n) (hk : k ∈ wires F) :
      relative (readWires F (flipWires ws)) k=relative (readWires F ws) k := by
    simp only [relative,flip_read F ws wm k hk,flip_read F ws wm .zero (valid 0)]
    exact (by decide : ∀ x y : Bool, ((!x) ^^ (!y))=(x ^^ y)) _ _
  rw [same (atGate F g).x (valid 1),same (atGate F g).y (valid 3),same (atGate F g).z (valid 4)]

def centeredSum (F : Formula n) (a b : Nat) :=
  total (fun ws => if readWires F ws .zero then 0 else gateFactors F a b (readWires F ws)) (wireWords F)

theorem free_reference (F : Formula n) (a b : Nat) (ref : Wire.zero ∈ wires F) :
    total (fun ws => gateFactors F a b (readWires F ws)) (wireWords F)=2*centeredSum F a b := by
  let chosen := fun ws => if readWires F ws .zero then 0 else gateFactors F a b (readWires F ws)
  have twice (ws : List Bool) : flipWires (flipWires ws)=ws := by simp [flipWires,List.map_map,Function.comp_def]
  have perm := cube_involution (wires F).length flipWires (fun ws hm => (cube_mem ..).mpr
    (by simpa only [flipWires,List.length_map] using (cube_mem ..).mp hm)) (fun ws _ => twice ws) chosen
  calc
    _=total (fun ws => chosen ws+chosen (flipWires ws)) (wireWords F) := by
      apply total_congr; intro ws wm
      simp only [chosen,flip_read F ws wm .zero ref,flip_factor F a b ws wm]
      cases readWires F ws .zero <;> simp
    _=_ := by
      rw [total_add,show total (fun ws => chosen (flipWires ws)) (wireWords F)=total chosen (wireWords F) from perm]
      exact (Nat.two_mul _).symm

theorem centered_intact_partition (F : Formula n) (c : Colors n) (a b : Nat) (hn : 0<n) :
    sliceMass F c (zeroMask F c) (rawMass F c a b)=
      2*cleanPower F c b*residualCount F c*centeredSum F a b := by
  rw [intact_partition,free_reference F a b (has_reference F hn)]
  ac_rfl

theorem numbered_intact_partition (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (hn : 0<n) :
    let a := Native.bad (Native.activityTable d)
    let b := Native.good (Native.activityTable d)
    sliceMass F c (zeroMask F c) (Native.numberedMass F c d) =
      2^(4*(rows F c).length+1)*(2*cleanPower F c b*residualCount F c*centeredSum F a b) := by
  dsimp only
  rw [←centered_intact_partition F c _ _ hn]
  unfold sliceMass
  rw [←total_mul]
  apply total_congr; intro xs _
  split
  · change Native.numberedMass F c d _=_
    rw [Native.numberedMass,Native.numbered_anchor_eq,Native.numbered_anchor_eq]
    change Native.nativeMass F c d _=_
    rw [Native.native_mass,Native.orbit_length]
  · exact (Nat.mul_zero _).symm

end RobustLift.Positive
