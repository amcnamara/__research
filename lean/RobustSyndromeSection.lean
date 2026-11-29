import RobustEncoder
import RobustPositiveGate
import RobustSyndromeCharge

/-! A clean section with every wire slope and all six active high bits chosen independently. -/
namespace RobustLift.Positive
open RobustLift

abbrev Raw := Nat → Bool
def addRaw (x y : Raw) : Raw := fun i => x i ^^ y i
def xorTwin (x y : Twin) : Twin := (x.1 ^^ y.1,x.2 ^^ y.2)

def rawActive (F : Formula n) (c : Colors n) (x : Raw) (g : GateID n) :=
  active (gateBits F c x g)

theorem active_add (F : Formula n) (c : Colors n) (x y : Raw) (g : GateID n) (m t) :
    rawActive F c (addRaw x y) g m t = xorTwin (rawActive F c x g m t) (rawActive F c y g m t) := rfl

def freeCell (F : Formula n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool) : Cell n → Twin
  | .gate o i => moduleSection o.2 (h o.1 o.2) (v (label F o)) i
  | .hub k _ => pair false (v k)

def freeSection (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool) : Raw :=
  rawWord (fun i => ((roster F c)[i]?.map (freeCell F v h)).getD (false,false))

private theorem at_cell (F : Formula n) (c : Colors n) (v : Wire n → Bool)
    (h : GateID n → Fin 6 → Bool) (x : Cell n) (hx : x ∈ roster F c) :
    readPair (freeSection F c v h) ((roster F c).idxOf x)=freeCell F v h x := by
  rw [freeSection,named_pair,idx_recovers _ x hx]; rfl

theorem free_gate (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool)
    (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) (i : Nat) (hi : i<15) :
    gateBits F c (freeSection F c v h) g m i = moduleSection m (h g m) (v (label F (g,m))) i := by
  unfold gateBits gateNames
  rw [at_cell F c v h _ (gate_listed F c _ (occ_mem F g hg m) i hi)]
  by_cases touch : i=attachIndex m
  · subst i
    simp only [rawGate,if_pos rfl,rawHub,freeCell,section_attach]
    rfl
  · simp [rawGate,touch,freeCell]

theorem free_hub (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool)
    (hub : Hub n) (hh : hub ∈ hubs F) (i : Nat) (hi : i<39) :
    hubBits F c (freeSection F c v h) hub i = pair false (v hub.1) := by
  unfold hubBits hubNames
  rw [at_cell F c v h _ (hub_listed F c hub hh i hi)]
  rfl

theorem free_active (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool)
    (g : GateID n) (hg : g ∈ gates F) (m : Fin 6) (t : Bool) :
    rawActive F c (freeSection F c v h) g m t = pair (h g m) (v (label F (g,m))) := by
  have bounds : ∀ (j : Fin 6) (b : Bool), activeIndex j b<15 := by decide
  unfold rawActive active
  rw [free_gate F c v h g hg m _ (bounds m t),section_active]

theorem free_clean (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool) :
    cleanLoss F c (freeSection F c v h)=0 := by
  unfold cleanLoss
  have gs : total (moduleLoss F c (freeSection F c v h)) (gates F)=0 := by
    apply total_zero; intro g hg
    apply total_zero; intro m _
    rw [clean_local 5 _ _ (free_gate F c v h g hg m),section_clean]
  have hs : total (atHubCost F c (freeSection F c v h)) (hubs F)=0 := by
    apply total_zero; intro x hx
    unfold atHubCost
    rw [clean_local 13 _ _ (free_hub F c v h x hx),clean_hub_section]
  rw [gs,hs]

def correctedRepresentative (F : Formula n) (c : Colors n) (x : Raw) :=
  addRaw x (freeSection F c (offset F c x) (fun g m => (gateBits F c x g m (5*(m.val/2))).1))

theorem unmarked_zero (F : Formula n) (c : Colors n) (x : Raw) (g : GateID n)
    (hg : g ∈ gates F) (good : marked F c x g=false) (m : Fin 6) (t : Bool) :
    rawActive F c (correctedRepresentative F c x) g m t = (false,false) := by
  have ok : moduleLoss F c x g=0 ∧ badTouches F c x g=0 := by
    simpa [marked] using good
  have hm := term_le (List.finRange 6) (fun m => cleanCharge 5 (gateBits F c x g m)) m (fin_mem m)
  change cleanCharge 5 (gateBits F c x g m) ≤ moduleLoss F c x g at hm
  have zero : cleanCharge 5 (gateBits F c x g m)=0 := Nat.eq_zero_of_le_zero (ok.1 ▸ hm)
  have value := active_uniform (gateBits F c x g) (fun j => offset F c x (label F (g,j)))
    m t zero (good_touch F c x g ok.2 m)
  change rawActive F c x g m t=_ at value
  rw [correctedRepresentative,active_add,free_active F c _ _ g hg,value]
  simp [xorTwin,pair]

def toggle (F : Formula n) (c : Colors n) (h : GateID n → Fin 6 → Bool) :=
  freeSection F c (fun _ => false) h

theorem toggle_active (F : Formula n) (c : Colors n) (x : Raw) (h : GateID n → Fin 6 → Bool)
    (g : GateID n) (hg : g ∈ gates F) :
    rawActive F c (addRaw x (toggle F c h)) g = shiftActive (rawActive F c x g) (h g) := by
  funext m t
  rw [active_add,toggle,free_active F c _ _ g hg]
  simp [shiftActive,toggleTwin,xorTwin,pair]

end RobustLift.Positive
