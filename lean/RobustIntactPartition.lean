import RobustIntactWeights

/-! Factor the exact intact mass through the numbered gate program with every fiber count retained. -/
namespace RobustLift.Positive
open RobustLift
open IndependentBlockSum (product)

def wireWords (F : Formula n) := cube (wires F).length
def gateWords (F : Formula n) := IndependentBlockSum.tuples (fun _ => highAlphabet) (gates F)
def wireRecord (F : Formula n) (c : Colors n) (x : Raw) := (wires F).map (wireBit F c x)
def gateRecord (F : Formula n) (c : Colors n) (x : Raw) := (gates F).map (fun g => capture (gateHigh F c x g))
def readWires (F : Formula n) := lookupTable false (wires F)
def readGates (F : Formula n) (hs : List SixPack) (g : GateID n) := useSix (lookupTable lowHigh (gates F) hs g)
def residualCount (F : Formula n) (c : Colors n) :=
  frameSize F c (fun _ => false) (fun _ _ => false)

theorem same_record (F : Formula n) (c : Colors n) (x : Raw) (ws : List Bool) (hs : List SixPack)
    (sizeW : ws.length=(wires F).length) (sizeH : hs.length=(gates F).length) :
    (wireRecord F c x=ws ∧ gateRecord F c x=hs) ↔ sameFrame F c x (readWires F ws) (readGates F hs)=true := by
  have wtable := tabulate_lookup false (wires F) ws (wires_nodup F) sizeW
  have htable := tabulate_lookup lowHigh (gates F) hs (gates_nodup F) sizeH
  have wireIff : wireRecord F c x=ws ↔ ∀ k ∈ wires F, wireBit F c x k=readWires F ws k := by
    rw [←wtable] at ⊢
    simpa only [wtable,wireRecord,readWires] using
      (List.map_inj_left (l := wires F) (f := wireBit F c x) (g := readWires F ws))
  have highIff : gateRecord F c x=hs ↔ ∀ o ∈ occurrences F, gateHigh F c x o.1 o.2=readGates F hs o.1 o.2 := by
    constructor
    · intro eq o ho
      have cells := List.map_inj_left.mp (eq.trans htable.symm) o.1 (occurrence_gate F o ho)
      have row := congrArg useSix cells
      rw [use_capture] at row
      exact congrFun row o.2
    · intro exactBits
      apply Eq.trans _ htable
      apply List.map_inj_left.mpr
      intro g hg
      have row := funext (fun m => exactBits (g,m) (occ_mem F g hg m))
      exact (congrArg capture row).trans (capture_use _)
  simp only [sameFrame,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,wireIff,highIff]

def collectFrame (F : Formula n) (c : Colors n) (f : Raw → Nat) (ws : List Bool) (hs : List SixPack) :=
  sliceMass F c (zeroMask F c) (fun x => if wireRecord F c x=ws ∧ gateRecord F c x=hs then f x else 0)

theorem partition_frames (F : Formula n) (c : Colors n) (f : Raw → Nat) :
    sliceMass F c (zeroMask F c) f =
      total (fun ws => total (collectFrame F c f ws) (gateWords F)) (wireWords F) := by
  let W := wireWords F
  let G := gateWords F
  let X := cube (width F c)
  let atom := fun xs ws hs =>
    let x := unpack xs
    if syndrome F c x=zeroMask F c then (if wireRecord F c x=ws ∧ gateRecord F c x=hs then f x else 0) else 0
  have word (xs : List Bool) : total (fun ws => total (atom xs ws) G) W =
      (if syndrome F c (unpack xs)=zeroMask F c then f (unpack xs) else 0) := by
    let x := unpack xs
    by_cases cl : syndrome F c x=zeroMask F c
    · have each (ws : List Bool) : total (atom xs ws) G=(if wireRecord F c x=ws then f x else 0) := by
        by_cases hit : wireRecord F c x=ws
        · simpa only [atom,show unpack xs=x from rfl,cl,hit,if_true,true_and] using
            @one_hit (List SixPack) (fun p q => inferInstance) G (words_unique_here F)
              (gateRecord F c x) (words_contain _ high_present _ _) (f x)
        · simp only [atom,show unpack xs=x from rfl,cl,hit,false_and,if_false,if_true]
          exact total_zero _ _ (fun _ _ => rfl)
      simp only [each,show unpack xs=x from rfl,cl,if_true]
      exact one_hit W (cube_unique _) (wireRecord F c x) ((cube_mem ..).mpr (List.length_map _)) _
    · simp only [atom,show unpack xs=x from rfl,cl,if_false]
      apply total_zero; intro _ _; exact total_zero _ _ (fun _ _ => rfl)
  calc
    _=total (fun xs => total (fun ws => total (atom xs ws) G) W) X :=
      total_congr _ _ _ (fun xs _ => (word xs).symm)
    _=total (fun ws => total (fun xs => total (atom xs ws) G) X) W := exchange X W _
    _=_ := total_congr W _ _ (fun ws _ => exchange X G (fun xs hs => atom xs ws hs))
where
  words_unique_here (F : Formula n) : (gateWords F).Nodup := words_unique highAlphabet high_unique (gates F)

theorem collected_weight (F : Formula n) (c : Colors n) (a b : Nat) (ws : List Bool) (hs : List SixPack)
    (wm : ws ∈ wireWords F) (gm : hs ∈ gateWords F) :
    collectFrame F c (rawMass F c a b) ws hs =
      (cleanPower F c b*fixedGates F a b (readWires F ws) (readGates F hs))*residualCount F c := by
  let v := readWires F ws
  let h := readGates F hs
  let E := cleanPower F c b*fixedGates F a b v h
  rw [residualCount,←frame_size_constant F c v h]
  unfold collectFrame frameSize sliceMass
  rw [←total_mul]
  apply total_congr
  intro xs _
  let x := unpack xs
  change (if syndrome F c x=zeroMask F c then
    (if wireRecord F c x=ws ∧ gateRecord F c x=hs then rawMass F c a b x else 0) else 0)=
      E*(if syndrome F c x=zeroMask F c then (sameFrame F c x v h).toNat else 0)
  by_cases clean : syndrome F c x=zeroMask F c
  · simp only [clean,if_true]
    have eq := same_record F c x ws hs ((cube_mem ..).mp wm) (word_length _ _ _ gm)
    by_cases hit : sameFrame F c x v h=true
    · rw [if_pos (eq.mpr hit),hit,Bool.toNat_true,Nat.mul_one]
      exact frame_atom F c a b x v h clean hit
    · have no : sameFrame F c x v h=false := by cases bit : sameFrame F c x v h <;> simp_all
      rw [if_neg (fun yes => hit (eq.mp yes)),no,Bool.toNat_false,Nat.mul_zero]
  · simp only [clean,if_false,Nat.mul_zero]

def gateFactors (F : Formula n) (a b : Nat) (v : WireValues n) :=
  product ((gates F).map (fun g => gatePolynomial a b
    (gateError (relative v (atGate F g).x) (relative v (atGate F g).y) (relative v (atGate F g).z)
      (atGate F g).inverted)))

theorem summed_gates (F : Formula n) (a b : Nat) (v : WireValues n) :
    total (fun hs => fixedGates F a b v (readGates F hs)) (gateWords F)=gateFactors F a b v := by
  unfold fixedGates readGates gateWords gateFactors
  have eq := sum_table_product lowHigh (gates F) (gates_nodup F) highAlphabet
    (fun g p => gateAtom F a b v g (useSix p))
  simpa only [gate_record_sum] using eq

/-- An absolute finite integer identity. The only logical sum left enumerates the wire bits. -/
theorem intact_partition (F : Formula n) (c : Colors n) (a b : Nat) :
    sliceMass F c (zeroMask F c) (rawMass F c a b)=
      (cleanPower F c b*residualCount F c)*
        total (fun ws => gateFactors F a b (readWires F ws)) (wireWords F) := by
  rw [partition_frames,←total_mul]
  apply total_congr; intro ws wm
  rw [←summed_gates,←total_mul]
  apply total_congr; intro hs hm
  rw [collected_weight F c a b ws hs wm hm]
  ac_rfl

end RobustLift.Positive
