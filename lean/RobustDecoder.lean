import RobustWiring

/-! Soundness on every raw assignment to the literal, compact, signed numbered rows. -/
namespace RobustLift

def allGroups (F : Formula n) (c : Colors n) :=
  (gates F).flatMap (fun g => gateGroups (gateNames F c g) (atGate F g).inverted) ++
  (hubs F).flatMap (fun h => cleanGroups 13 (hubNames F c h))

def rows (F : Formula n) (c : Colors n) := numberedRows 0 (allGroups F c)
def H (F : Formula n) (c : Colors n) (w : Nat → Bool) :=
  total (fun r => (wrong w r).toNat) (rows F c)

def gateBits (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) : LocalBits :=
  fun m i => readPair w (gateNames F c g m i)

def hubBits (F : Formula n) (c : Colors n) (w : Nat → Bool) (h : Hub n) (i : Nat) :=
  readPair w (hubNames F c h i)

def offset (F : Formula n) (c : Colors n) (w : Nat → Bool) (k : Wire n) :=
  majority (vertices (side F k)) (fun v => opinion (hubBits F c w (k,v)))

def decoded (F : Formula n) (c : Colors n) (w : Nat → Bool) (k : Wire n) :=
  offset F c w k ^^ offset F c w .zero

def dec (F : Formula n) (c : Colors n) (w : Nat → Bool) (i : Nat) := decoded F c w (.input i)

def badHub (F : Formula n) (c : Colors n) (w : Nat → Bool) (h : Hub n) :=
  missed (opinion (hubBits F c w h)) (offset F c w h.1)

def badTouches (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) :=
  total (fun m => badHub F c w (placed F (g,m))) (List.finRange 6)

def atGateCost (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) :=
  gateCharge (gateBits F c w g) (atGate F g).inverted

def atHubCost (F : Formula n) (c : Colors n) (w : Nat → Bool) (h : Hub n) := cleanCharge 13 (hubBits F c w h)

theorem printed_cost (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    H F c w = total (atGateCost F c w) (gates F) + total (atHubCost F c w) (hubs F) := by
  rw [H,rows,numbered_cost,allGroups,total_append,total_flatMap,total_flatMap]
  simp only [gate_group_cost,clean_group_cost]
  rfl

theorem signal_slope (g : Gate n) (v : Wire n → Bool) (hz : v .zero=false) (r : Bool) (m : Fin 6) :
    wireSlopes r (v g.x) (v g.y) (v g.z) m = (r ^^ v (signal g m)) := by
  have step : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases step m with eq|eq|eq|eq|eq|eq <;> subst m <;> simp [wireSlopes,six,signal,hz]

private theorem rounded_slope (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) (m : Fin 6) :
    let a := atGate F g
    let v := decoded F c w
    wireSlopes (offset F c w .zero) (v a.x) (v a.y) (v a.z) m = offset F c w (label F (g,m)) := by
  dsimp only
  rw [signal_slope _ _ (by simp [decoded])]
  have bit : ∀ a b : Bool, (a ^^ (b ^^ a))=b := by decide
  exact bit _ _

theorem good_touch (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n)
    (h : badTouches F c w g=0) (m : Fin 6) :
    slope (gateBits F c w g m (attachIndex m)) = offset F c w (label F (g,m)) := by
  let p := placed F (g,m)
  have small := term_le (List.finRange 6) (fun m => badHub F c w (placed F (g,m))) m (fin_mem m)
  change badHub F c w p ≤ badTouches F c w g at small
  rw [h] at small
  have vote : opinion (hubBits F c w p)=some (offset F c w p.1) := by
    by_cases eq : opinion (hubBits F c w p)=some (offset F c w p.1)
    · exact eq
    · simp [badHub,missed,eq] at small
  have id := opinion_some _ vote (hubPin m)
  change slope (readPair w (gateNames F c g m (attachIndex m)))=_
  rw [common_gate_pin]
  exact id

private theorem gate_bill (F : Formula n) (c : Colors n) (w : Nat → Bool) (g : GateID n) :
    4+2*gateLoss (atGate F g) (decoded F c w) ≤ atGateCost F c w g + 2*badTouches F c w g := by
  let a := atGate F g
  let v := decoded F c w
  by_cases h : badTouches F c w g=0
  · rw [h,Nat.mul_zero,Nat.add_zero]
    exact gate_lower _ (offset F c w .zero) (v a.x) (v a.y) (v a.z) a.inverted
      (fun m => (good_touch F c w g h m).trans (rounded_slope F c w g m).symm)
  · have lb : 4≤atGateCost F c w g := gate_baseline _ _
    have bit : ∀ b : Bool, b.toNat≤1 := by decide
    have cap : gateLoss (atGate F g) (decoded F c w)≤1 := bit _
    omega

theorem four_hub_bills (gap : MGGGap) (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    4*total (badHub F c w) (hubs F) ≤ total (atHubCost F c w) (hubs F) := by
  rw [←total_mul,hubs,paired,total_flatMap,total_flatMap]
  apply total_le; intro k _
  rw [total_map,total_map,total_mul]
  apply four_charged_hubs gap (side F k) (square_bounds _).1 (fun v => hubBits F c w (k,v))
  intro v hv j a b ha hb
  obtain ⟨i,shared⟩ := common_wire_pin F c k v hv j
  have same := congrArg (fun q => slope (readPair w q)) shared
  exact (opinion_some _ ha i).symm.trans (same.trans (opinion_some _ hb i))

private theorem all_bills (gap : MGGGap) (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    2*total (badHub F c w) (hubs F) ≤ total (atHubCost F c w) (hubs F) := by
  have bound := four_hub_bills gap F c w
  omega

theorem touch_sum (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    total (badHub F c w) ((occurrences F).map (placed F)) = total (badTouches F c w) (gates F) := by
  rw [total_map,occurrences,paired,total_flatMap]
  apply total_congr; intro g _
  rw [total_map]; rfl

theorem decoder_additive (gap : MGGGap) (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    4*(gates F).length+2*oldLoss F (dec F c w) ≤ H F c w := by
  have covered := subset_total (badHub F c w) ((occurrences F).map (placed F)) (hubs F)
    (placements_distinct F) (fun h hm => by
      obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hm
      exact placed_mem F o ho)
  rw [touch_sum] at covered
  have pay := all_bills gap F c w
  have gatePay := total_le (gates F) _ _ (fun g _ => gate_bill F c w g)
  rw [total_add,total_const,total_mul,total_add,total_mul] at gatePay
  have old := circuit_lower F (decoded F c w) (by simp [decoded])
  change oldLoss F (dec F c w) ≤ _ at old
  rw [printed_cost]
  omega

/-- Every raw word, every finite ternary CNF, and every fifteen-color routing. -/
theorem decoder_loss (gap : MGGGap) (F : Formula n) (c : Colors n) (w : Nat → Bool) :
    2*oldLoss F (dec F c w) ≤ H F c w - 4*(gates F).length := by
  have h := decoder_additive gap F c w
  omega

private theorem quartet_length (gs : List Group) (start : Nat) :
    (numberedRows start gs).length=4*gs.length := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih => simp [numberedRows,even,ih,Nat.mul_add,Nat.add_comm] <;> omega

private theorem flat_length (xs : List α) (f : α → List β) :
    (xs.flatMap f).length=total (fun x => (f x).length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

set_option maxRecDepth 8000 in
theorem printed_length (F : Formula n) (c : Colors n) :
    (rows F c).length=496*(gates F).length+624*(hubs F).length := by
  have hc : (cleanScopes 13).length=156 := by decide
  simp only [rows,quartet_length,allGroups,List.length_append,flat_length,gate_size,cleanGroups,
    List.length_map,hc,total_const,Nat.mul_add,Nat.mul_assoc]
  omega

end RobustLift
