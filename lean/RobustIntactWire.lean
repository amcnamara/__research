import RobustSyndromeFiber

/-! Exact wire values in a clean numbered word, with no spectral hypothesis. -/
namespace RobustLift.Positive
open RobustLift

private theorem packed_lt {s x y : Nat} (hx : x<s) (hy : y<s) : x*s+y<s*s := by
  calc
    _ < x*s+s := Nat.add_lt_add_left hy _
    _ = (x+1)*s := (Nat.succ_mul x s).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hx

private theorem packed_coords {s : Nat} (hs : 0<s) (x y : Nat) (hy : y<s) :
    (x*s+y)/s=x ∧ (x*s+y)%s=y := by
  rw [Nat.mul_comm x s,Nat.mul_add_div hs,Nat.mul_add_mod,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy]
  exact ⟨Nat.add_zero _,rfl⟩

private theorem shear_source {s x y : Nat} (hs : 0<s) (hx : x<s) (hy : y<s) :
    ∃ a, a<s ∧ (a+2*y)%s=x ∧ (a+2*y+1)%s=(x+1)%s := by
  let a := (x+2*s-2*y)%s
  have got : (a+2*y)%s=x := by
    rw [show (a+2*y)%s=(x+2*s-2*y+2*y)%s from Nat.mod_add_mod _ _ _]
    rw [Nat.sub_add_cancel (by omega),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
  exact ⟨a,Nat.mod_lt _ hs,got,by rw [←Nat.mod_add_mod (a+2*y) s 1,got]⟩

/-- Equal labels along the four forward shears force equal labels on the whole square. -/
theorem grid_constant (s : Nat) (hs : 0<s) (t : Nat → α)
    (step : ∀ v ∈ vertices s, ∀ j : Fin 8, neighbor s v j ∈ vertices s → t v=t (neighbor s v j))
    (v : Nat) (hv : v ∈ vertices s) : t v=t 0 := by
  have xstep (x y : Nat) (hx : x+1<s) (hy : y<s) :
      t (x*s+y)=t ((x+1)*s+y) := by
    obtain ⟨a,ha,h0,h1⟩ := shear_source hs (by omega : x<s) hy
    obtain ⟨ax,ay⟩ := packed_coords hs a y hy
    have e0 : neighbor s (a*s+y) 0=x*s+y := by
      simpa only [neighbor,ax,ay,Fin.val_zero,Nat.zero_mod,Nat.zero_lt_succ,if_true,
        Nat.add_zero] using congrArg (fun k => k*s+y) h0
    have e1 : neighbor s (a*s+y) 1=(x+1)*s+y := by
      change (((a*s+y)/s+2*((a*s+y)%s)+1)%s)*s+(a*s+y)%s=(x+1)*s+y
      rw [ax,ay,h1,Nat.mod_eq_of_lt hx]
    have root := List.mem_range.mpr (packed_lt ha hy)
    have first := step (a*s+y) root 0 (e0 ▸ List.mem_range.mpr (packed_lt (by omega) hy))
    have last := step (a*s+y) root 1 (e1 ▸ List.mem_range.mpr (packed_lt hx hy))
    rw [e0] at first
    rw [e1] at last
    exact first.symm.trans last
  have ystep (x y : Nat) (hx : x<s) (hy : y+1<s) :
      t (x*s+y)=t (x*s+(y+1)) := by
    obtain ⟨a,ha,h0,h1⟩ := shear_source hs (by omega : y<s) hx
    obtain ⟨ax,ay⟩ := packed_coords hs x a ha
    have e0 : neighbor s (x*s+a) 2=x*s+y := by
      change ((x*s+a)/s)*s+(((x*s+a)%s+2*((x*s+a)/s)+0)%s)=x*s+y
      rw [ax,ay,Nat.add_zero,h0]
    have e1 : neighbor s (x*s+a) 3=x*s+(y+1) := by
      change ((x*s+a)/s)*s+(((x*s+a)%s+2*((x*s+a)/s)+1)%s)=x*s+(y+1)
      rw [ax,ay,h1,Nat.mod_eq_of_lt hy]
    have root := List.mem_range.mpr (packed_lt hx ha)
    have first := step (x*s+a) root 2 (e0 ▸ List.mem_range.mpr (packed_lt hx (by omega)))
    have last := step (x*s+a) root 3 (e1 ▸ List.mem_range.mpr (packed_lt hx hy))
    rw [e0] at first
    rw [e1] at last
    exact first.symm.trans last
  have atX (x : Nat) (hx : x<s) : t (x*s)=t 0 := by
    induction x with
    | zero => simp
    | succ x ih =>
      have h := xstep x 0 hx hs
      simpa using h.symm.trans (by simpa using ih (by omega))
  have atXY (x y : Nat) (hx : x<s) (hy : y<s) : t (x*s+y)=t 0 := by
    induction y with
    | zero => simpa using atX x hx
    | succ y ih => exact (ystep x y hx hy).symm.trans (ih (by omega))
  have bound := List.mem_range.mp hv
  have value := atXY (v/s) (v%s) ((Nat.div_lt_iff_lt_mul hs).mpr bound) (Nat.mod_lt _ hs)
  rwa [Nat.mul_comm (v/s),Nat.div_add_mod] at value

def wireBit (F : Formula n) (c : Colors n) (w : Raw) (k : Wire n) :=
  slope (hubBits F c w (k,0) 0)

def gateHigh (F : Formula n) (c : Colors n) (w : Raw) (g : GateID n) (m : Fin 6) :=
  (gateBits F c w g m (5*(m.val/2))).1

private theorem hub_flat (F : Formula n) (c : Colors n) (w : Raw) (h : Hub n)
    (member : h ∈ hubs F) (clean : cleanLoss F c w=0) (i : Fin 39) :
    slope (hubBits F c w h i.val)=slope (hubBits F c w h 0) := by
  apply Decidable.byContradiction; intro diff
  have debt := mixed_hub_charge (hubBits F c w h) i diff
  have term := term_le (hubs F) (atHubCost F c w) h member
  change cleanCharge 13 (hubBits F c w h)≤_ at term
  unfold cleanLoss at clean
  omega

theorem hub_wire_bit (F : Formula n) (c : Colors n) (w : Raw) (k : Wire n)
    (hk : k ∈ wires F) (clean : cleanLoss F c w=0) (v : Nat)
    (hv : v ∈ vertices (side F k)) (i : Fin 39) :
    slope (hubBits F c w (k,v) i.val)=wireBit F c w k := by
  have listed (p) (hp : p ∈ vertices (side F k)) : (k,p) ∈ hubs F :=
    List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  refine (hub_flat F c w (k,v) (listed v hv) clean i).trans ?_
  apply grid_constant (side F k) (square_bounds _).1 (fun p => slope (hubBits F c w (k,p) 0)) _ v hv
  intro p hp j hnext
  obtain ⟨pin,seam⟩ := common_wire_pin F c k p hp j
  have left := hub_flat F c w (k,p) (listed p hp) clean pin
  have right := hub_flat F c w (k,neighbor (side F k) p j) (listed _ hnext) clean pin
  have same := congrArg (fun name => slope (readPair w name)) seam
  exact left.symm.trans (same.trans right)

theorem clean_active_model (F : Formula n) (c : Colors n) (w : Raw) (g : GateID n)
    (hg : g ∈ gates F) (clean : cleanLoss F c w=0) :
    rawActive F c w g=normal (gateHigh F c w g) (fun m => wireBit F c w (label F (g,m))) := by
  funext m t
  have term := term_le (gates F) (moduleLoss F c w) g hg
  have item := term_le (List.finRange 6) (fun j => cleanCharge 5 (gateBits F c w g j)) m (fin_mem m)
  change cleanCharge 5 (gateBits F c w g m)≤moduleLoss F c w g at item
  have totalZero := clean
  unfold cleanLoss at totalZero
  apply active_uniform _ _ _ _ (by omega)
  let k := label F (g,m)
  let v := (placed F (g,m)).2
  have listed := placed_mem F (g,m) (occ_mem F g hg m)
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp listed
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
  have keq : j=k := congrArg Prod.fst eq
  have veq : p=v := congrArg Prod.snd eq
  have wire := hub_wire_bit F c w k (keq ▸ hj) clean v (veq ▸ keq ▸ hp) (hubPin m)
  change slope (readPair w (gateNames F c g m (attachIndex m)))=_
  rw [common_gate_pin]
  exact wire

end RobustLift.Positive
