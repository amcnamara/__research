import RobustIntactWire

/-! All wire values and gate high bits have exactly the same full clean-fiber size. -/
namespace RobustLift.Positive
open RobustLift

abbrev WireValues (n : Nat) := Wire n → Bool
abbrev GateHighs (n : Nat) := GateID n → Fin 6 → Bool

private theorem raw_xor_twice (x d : Raw) : addRaw (addRaw x d) d=x := by
  funext i; exact (by decide : ∀ x d : Bool, ((x ^^ d) ^^ d)=x) _ _

theorem translate_cube (N : Nat) (d : Raw) (hd : Fits N d) (weight : Raw → Nat) :
    total (fun xs => weight (addRaw (unpack xs) d)) (cube N)=
      total (fun xs => weight (unpack xs)) (cube N) := by
  let P := fun xs => pack N (addRaw (unpack xs) d)
  have event (x : List Bool) (hx : x ∈ cube N) : unpack (P x)=addRaw (unpack x) d :=
    unpack_pack _ (add_fits _ _ (((cube_mem N x).mp hx) ▸ unpack_fits x) hd)
  calc
    _=total (fun xs => weight (unpack (P xs))) (cube N) :=
      total_congr _ _ _ (fun x hx => congrArg weight (event x hx).symm)
    _=_ := by
      refine cube_involution N P (fun _ _ => (cube_mem ..).mpr (pack_length ..)) ?_ (fun xs => weight (unpack xs))
      intro x hx
      change pack N (addRaw (unpack (P x)) d)=x
      rw [event x hx,raw_xor_twice,←(cube_mem N x).mp hx,pack_unpack]

theorem shift_syndrome (F : Formula n) (c : Colors n) (x : Raw) (v : WireValues n) (h : GateHighs n) :
    syndrome F c (addRaw x (freeSection F c v h))=syndrome F c x := by
  apply List.map_inj_left.mpr
  intro r member
  change rowBit (addRaw x (freeSection F c v h)) r=rowBit x r
  rw [row_add,free_row F c v h r member,Bool.xor_false]

theorem translate_intact (F : Formula n) (c : Colors n) (v : WireValues n) (h : GateHighs n)
    (weight : Raw → Nat) :
    sliceMass F c (zeroMask F c) (fun x => weight (addRaw x (freeSection F c v h)))=
      sliceMass F c (zeroMask F c) weight := by
  let d := freeSection F c v h
  let only := fun x => if syndrome F c x=zeroMask F c then weight x else 0
  calc
    _=total (fun xs => only (addRaw (unpack xs) d)) (cube (width F c)) := by
      apply total_congr; intro xs _
      simp only [only,d,shift_syndrome]
    _=_ := translate_cube _ _ (section_fits F c v h) only

private theorem origin_hub (F : Formula n) (k : Wire n) (hk : k ∈ wires F) : (k,0) ∈ hubs F := by
  have sidePos := (square_bounds (onWire F k).length).1
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.mul_pos sidePos sidePos),rfl⟩⟩

theorem shift_wire (F : Formula n) (c : Colors n) (x : Raw) (v : WireValues n) (h : GateHighs n)
    (k : Wire n) (hk : k ∈ wires F) :
    wireBit F c (addRaw x (freeSection F c v h)) k=(wireBit F c x k ^^ v k) := by
  have site := free_hub F c v h (k,0) (origin_hub F k hk) 0 (by decide)
  have pull (w d : Raw) (i : Nat) : readPair (addRaw w d) i=xorTwin (readPair w i) (readPair d i) := rfl
  have lin (p : Twin) (t : Bool) : slope (xorTwin p (pair false t))=(slope p ^^ t) := by
    obtain ⟨a,b⟩ := p; cases a <;> cases b <;> cases t <;> rfl
  change slope (readPair (addRaw x _) _)=(slope (readPair x _) ^^ _)
  rw [pull,show readPair (freeSection F c v h) (hubNames F c (k,0) 0)=pair false (v k) from site,lin]

theorem shift_high (F : Formula n) (c : Colors n) (x : Raw) (v : WireValues n) (h : GateHighs n)
    (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) :
    gateHigh F c (addRaw x (freeSection F c v h)) g m=(gateHigh F c x g m ^^ h g m) := by
  have site := congrArg Prod.fst (free_active F c v h g hg m false)
  change _=h g m at site
  change (gateHigh F c x g m ^^ (rawActive F c (freeSection F c v h) g m false).1)=_
  rw [site]

def sameFrame (F : Formula n) (c : Colors n) (x : Raw) (v : WireValues n) (h : GateHighs n) :=
  (wires F).all (fun k => wireBit F c x k==v k) &&
    (occurrences F).all (fun o => gateHigh F c x o.1 o.2==h o.1 o.2)

def frameSize (F : Formula n) (c : Colors n) (v : WireValues n) (h : GateHighs n) :=
  sliceMass F c (zeroMask F c) (fun x => (sameFrame F c x v h).toNat)

theorem occurrence_gate (F : Formula n) (o : Occ n) (ho : o ∈ occurrences F) : o.1 ∈ gates F := by
  obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp ho
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hm
  exact hg

/-- All finite raw words are counted, including the degrees of freedom on the hub shores. -/
theorem frame_size_constant (F : Formula n) (c : Colors n) (v : WireValues n) (h : GateHighs n) :
    frameSize F c v h=frameSize F c (fun _ => false) (fun _ _ => false) := by
  unfold frameSize
  rw [←translate_intact F c v h (fun x => (sameFrame F c x (fun _ => false) (fun _ _ => false)).toNat)]
  apply total_congr
  intro xs _
  split
  · apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [sameFrame,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
    have iff' : ∀ a b : Bool, a=b ↔ (a ^^ b)=false := by decide
    constructor
    · rintro ⟨wire,high⟩
      exact ⟨fun k hk => (shift_wire F c _ v h k hk).trans ((iff' _ _).mp (wire k hk)),
        fun o ho => (shift_high F c _ v h o.1 (occurrence_gate F o ho) o.2).trans ((iff' _ _).mp (high o ho))⟩
    · rintro ⟨wire,high⟩
      exact ⟨fun k hk => (iff' _ _).mpr ((shift_wire F c _ v h k hk).symm.trans (wire k hk)),
        fun o ho => (iff' _ _).mpr ((shift_high F c _ v h o.1 (occurrence_gate F o ho) o.2).symm.trans (high o ho))⟩
  · rfl

end RobustLift.Positive
