import RobustDecoder

/-! An actual signed-site section with exactly four errors per gate and two per failed clause. -/
namespace RobustLift

def rawWord (v : Nat → Twin) (j : Nat) := rawBit v (j-1)

theorem named_pair (v : Nat → Twin) (i : Nat) : readPair (rawWord v) i=v i := by
  apply Prod.ext
  · simp [readPair,rawWord,name]
  · simp [readPair,rawWord,name]

def localSection (F : Formula n) (v : Wire n → Bool) (r : Bool) (g : GateID n) :=
  let a := atGate F g
  gateSection r (v a.x) (v a.y) (v a.z) a.inverted

def cellSection (F : Formula n) (v : Wire n → Bool) (r : Bool) : Cell n → Twin
  | .gate o i => localSection F v r o.1 o.2 i
  | .hub k _ => pair false (r ^^ v k)

def compactSection (F : Formula n) (c : Colors n) (v : Wire n → Bool) (r : Bool) (i : Nat) :=
  ((roster F c)[i]?.map (cellSection F v r)).getD (false,false)

def enc (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool) :=
  rawWord (compactSection F c (propagate F x) r)

private theorem read_section (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool) (f : Cell n)
    (hf : f ∈ roster F c) : readPair (enc F c x r) ((roster F c).idxOf f)=cellSection F (propagate F x) r f := by
  rw [enc,named_pair,compactSection,idx_recovers _ f hf]
  rfl

theorem read_gate_section (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool)
    (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) (i : Nat) (hi : i<15) :
    gateBits F c (enc F c x r) g m i=localSection F (propagate F x) r g m i := by
  unfold gateBits gateNames
  rw [read_section F c x r _ (gate_listed F c _ (occ_mem F g hg m) i hi)]
  by_cases touch : i=attachIndex m
  · subst i
    simp only [rawGate,if_pos rfl,rawHub,cellSection]
    unfold localSection gateSection
    rw [section_attach,signal_slope _ _ rfl]
    rfl
  · simp [rawGate,touch,cellSection]

theorem read_hub_section (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool)
    (h : Hub n) (hh : h ∈ hubs F) (i : Nat) (hi : i<39) :
    hubBits F c (enc F c x r) h i=pair false (r ^^ propagate F x h.1) := by
  unfold hubBits hubNames
  rw [read_section F c x r _ (hub_listed F c h hh i hi)]
  rfl

private theorem clean_local (q : Nat) (w v : Nat → Twin) (same : ∀ i, i<3*q → w i=v i) :
    cleanCharge q w = cleanCharge q v := by
  apply total_congr; intro s hs
  obtain ⟨a,ha,bs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp bs
  have al := List.mem_range.mp ha
  have bl := List.mem_range.mp (List.mem_filter.mp hb).1
  have ml := Nat.mod_lt (2*b+q-a) (by omega : 0<q)
  simp only [triple]
  rw [same a (by omega),same (q+b) (by omega),same (2*q+(2*b+q-a)%q) (by omega)]

private theorem gate_local (w v : LocalBits) (inv : Bool) (same : ∀ m i, i<15 → w m i=v m i) :
    gateCharge w inv=gateCharge v inv := by
  have eq : active w=active v := by
    have bounds : ∀ m t, activeIndex m t<15 := by decide
    funext m t; exact same _ _ (bounds m t)
  unfold gateCharge; rw [eq]
  exact congrArg (fun a => a+crossCharge (active v) inv)
    (total_congr (List.finRange 6) _ _ (fun m _ => clean_local 5 _ _ (same m)))

theorem encoder_attains (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool) :
    H F c (enc F c x r) = 4*(gates F).length+2*oldLoss F x := by
  let w := enc F c x r
  let v := propagate F x
  have gatesEq := total_congr (gates F) (atGateCost F c w) (fun g => 4+2*gateLoss (atGate F g) v)
    (fun g hg => (gate_local _ _ _ (read_gate_section F c x r g hg)).trans (gate_attain _ _ _ _ _))
  have hubsEq : total (atHubCost F c w) (hubs F)=0 := total_zero _ _ (fun h hh =>
    (clean_local 13 _ _ (read_hub_section F c x r h hh)).trans (clean_hub_section _))
  change H F c w=_
  rw [printed_cost,gatesEq,hubsEq,Nat.add_zero,total_add,total_const,total_mul,circuit_attain]

private theorem constant_vote (w : Nat → Twin) (d : Bool) (h : ∀ i : Fin 39, slope (w i.val)=d) :
    opinion w=some d := by
  have first := h (0 : Fin 39)
  change slope (w 0)=d at first
  unfold opinion
  rw [if_pos (fun i => (h i).trans first.symm),first]

private theorem constant_majority (xs : List Nat) (t : Nat → Opinion) (d : Bool) (positive : 0<xs.length)
    (h : ∀ i ∈ xs, t i=some d) : majority xs t=d := by
  have count (a : Opinion) : countTag xs t a=(decide (some d=a)).toNat*xs.length := by
    rw [←total_const]
    exact total_congr xs _ _ (fun i hi => by rw [h i hi])
  cases d <;> simp [majority,count,positive]

theorem encoder_offset (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool) (k : Wire n)
    (hk : k ∈ wires F) : offset F c (enc F c x r) k=(r ^^ propagate F x k) := by
  apply constant_majority
  · simpa [vertices] using Nat.mul_pos (square_bounds _).1 (square_bounds (onWire F k).length).1
  · intro v hv
    have hh : (k,v) ∈ hubs F := List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
    apply constant_vote
    intro i; rw [read_hub_section F c x r _ hh _ i.isLt]
    simp [slope,pair]

theorem encoder_roundtrip (F : Formula n) (c : Colors n) (x : Nat → Bool) (r : Bool) (u : Nat)
    (hk : Wire.input u ∈ wires F) (hr : Wire.zero ∈ wires F) : dec F c (enc F c x r) u=x u := by
  rw [dec,decoded,encoder_offset F c x r _ hk,encoder_offset F c x r _ hr]
  have bit : ∀ a b : Bool, ((a ^^ b) ^^ (a ^^ false))=b := by decide
  exact bit r (x u)

private theorem used_signal (F : Formula n) (i : Fin n) (j : Fin 5) (m : Fin 6) (hj : j ∈ nodes (F i)) :
    signal (atGate F (i,j)) m ∈ wires F := by
  have hg : (i,j) ∈ gates F := List.mem_flatMap.mpr ⟨i,fin_mem i,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  exact (mem_firsts ..).mpr (List.mem_map.mpr ⟨((i,j),m),occ_mem F _ hg m,rfl⟩)

private theorem used_input (F : Formula n) (i : Fin n) (j : Fin 3) :
    Wire.input (localLiteral (F i) j).site ∈ wires F := by
  have cases3 : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases cases3 j with e|e|e <;> subst j
  · cases neg : (F i).1.negative
    · exact used_signal F i 0 1 (by simp [nodes,neg])
    · simpa [signal,atGate,falseWire,localLiteral,neg] using used_signal F i 3 1 (by simp [nodes])
  · cases neg : (F i).2.1.negative
    · exact used_signal F i 1 1 (by simp [nodes,neg])
    · simpa [signal,atGate,falseWire,localLiteral,neg] using used_signal F i 3 3 (by simp [nodes])
  · cases neg : (F i).2.2.negative
    · exact used_signal F i 2 1 (by simp [nodes,neg])
    · simpa [signal,atGate,falseWire,localLiteral,neg] using used_signal F i 4 3 (by simp [nodes])

theorem decoder_recovers_every_source_literal (F : Formula n) (c : Colors n) (x : Nat → Bool)
    (r : Bool) (i : Fin n) (j : Fin 3) :
    dec F c (enc F c x r) (localLiteral (F i) j).site = x (localLiteral (F i) j).site :=
  encoder_roundtrip F c x r _ (used_input F i j) (used_signal F i 3 0 (by simp [nodes]))

end RobustLift
