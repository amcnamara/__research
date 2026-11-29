import RobustSyndromeSection

/-! An activity-independent involution between clean-parity fibers on the received raw sites. -/
namespace RobustLift.Positive
open RobustLift

def rowBit (w : Raw) (r : Triple Nat) := parity (triple w r)

private def localRows (q : Nat) (number : Nat → Nat) :=
  (cleanScopes q).flatMap fun s => even.map fun t =>
    (name (number s.1) (t.testBit 0), name (number s.2.1) (t.testBit 1), name (number s.2.2) (t.testBit 2))

def cleanRows (F : Formula n) (c : Colors n) :=
  (gates F).flatMap (fun g => (List.finRange 6).flatMap fun m => localRows 5 (gateNames F c g m)) ++
  (hubs F).flatMap (fun hub => localRows 13 (hubNames F c hub))

def syndrome (F : Formula n) (c : Colors n) (w : Raw) := (cleanRows F c).map (rowBit w)
def crossLoss (F : Formula n) (c : Colors n) (w : Raw) :=
  total (fun g => crossCharge (rawActive F c w g) (atGate F g).inverted) (gates F)

private theorem local_rows_cost (q : Nat) (number : Nat → Nat) (w : Raw) :
    total (fun r => (rowBit w r).toNat) (localRows q number)=
      cleanCharge q (fun i => readPair w (number i)) := by
  unfold localRows cleanCharge
  rw [total_flatMap]
  apply total_congr
  intro s _
  simp only [total_map,rowBit,cost,Kind.rhs,Bool.xor_false,triple,atAddress,parity,read_side]

theorem clean_rows_cost (F : Formula n) (c : Colors n) (x : Raw) :
    total (fun r => (rowBit x r).toNat) (cleanRows F c)=cleanLoss F c x := by
  unfold cleanRows cleanLoss
  simp only [total_append,total_flatMap,local_rows_cost,moduleLoss,atHubCost,gateBits,hubBits]
  rfl

theorem full_loss (F : Formula n) (c : Colors n) (x : Raw) :
    H F c x = cleanLoss F c x+crossLoss F c x := by
  rw [printed_cost]
  unfold atGateCost gateCharge cleanLoss moduleLoss crossLoss rawActive
  rw [total_add]
  omega

theorem row_add (x y : Raw) (r : Triple Nat) : rowBit (addRaw x y) r=(rowBit x r ^^ rowBit y r) := by
  exact (by decide : ∀ a b c d e f : Bool,
    ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f))=((a ^^ b ^^ c) ^^ (d ^^ e ^^ f)))
    (x r.1) (x r.2.1) (x r.2.2) (y r.1) (y r.2.1) (y r.2.2)

theorem free_row (F : Formula n) (c : Colors n) (v : Wire n → Bool) (h : GateID n → Fin 6 → Bool)
    (r : Triple Nat) (hr : r ∈ cleanRows F c) : rowBit (freeSection F c v h) r=false := by
  have bound := term_le (cleanRows F c) (fun i => (rowBit (freeSection F c v h) i).toNat) r hr
  rw [clean_rows_cost,free_clean] at bound
  exact Bool.toNat_eq_zero.mp (Nat.eq_zero_of_le_zero bound)

def mateHigh (F : Formula n) (c : Colors n) (u x : Raw) (g : GateID n) :=
  if g ∈ gates F then align
    (preference (rawActive F c (addRaw x (correctedRepresentative F c u)) g) (atGate F g).inverted)
    (preference (rawActive F c x g) (atGate F g).inverted)
  else fun _ => false

def mate (F : Formula n) (c : Colors n) (u x : Raw) :=
  addRaw (addRaw x (correctedRepresentative F c u)) (toggle F c (mateHigh F c u x))

private theorem swap_base (x a h : Raw) : addRaw (addRaw (addRaw x a) h) a=addRaw x h := by
  funext i
  exact (by decide : ∀ x a h : Bool, (((x ^^ a) ^^ h) ^^ a)=(x ^^ h)) (x i) (a i) (h i)

theorem same_alignment (F : Formula n) (c : Colors n) (u x : Raw) :
    mateHigh F c u (mate F c u x)=mateHigh F c u x := by
  funext g
  by_cases hg : g ∈ gates F
  · simp only [mateHigh,if_pos hg,mate,swap_base,toggle_active F c _ _ g hg,shift_preference]
    exact align_same_shift _ _ _
  · simp only [mateHigh,if_neg hg]

theorem mate_twice (F : Formula n) (c : Colors n) (u x : Raw) :
    mate F c u (mate F c u x)=x := by
  change addRaw (addRaw (mate F c u x) (correctedRepresentative F c u))
    (toggle F c (mateHigh F c u (mate F c u x)))=x
  rw [same_alignment,mate,swap_base]
  funext i
  exact (by decide : ∀ x h : Bool, ((x ^^ h) ^^ h)=x) _ _

theorem mate_row (F : Formula n) (c : Colors n) (u x : Raw) (r : Triple Nat)
    (hr : r ∈ cleanRows F c) : rowBit (mate F c u x) r=(rowBit x r ^^ rowBit u r) := by
  simp only [mate,correctedRepresentative,toggle,row_add,free_row F c _ _ r hr,Bool.xor_false]

private theorem good_active (F : Formula n) (c : Colors n) (u x : Raw) (g : GateID n)
    (hg : g ∈ gates F) (good : marked F c u g=false) :
    rawActive F c (addRaw x (correctedRepresentative F c u)) g=rawActive F c x g := by
  funext m t
  rw [active_add,unmarked_zero F c u g hg good]
  simp [xorTwin]

private theorem gate_pair (F : Formula n) (c : Colors n) (u x : Raw) (g : GateID n)
    (hg : g ∈ gates F) :
    crossCharge (rawActive F c x g) (atGate F g).inverted ≤
      crossCharge (rawActive F c (mate F c u x) g) (atGate F g).inverted+2*(marked F c u g).toNat := by
  rw [mate,toggle_active F c _ _ g hg]
  cases good : marked F c u g with
  | true =>
    simpa only [Bool.toNat_true,Nat.mul_one,mateHigh,if_pos hg] using
      (paired_cross_charge (rawActive F c (addRaw x (correctedRepresentative F c u)) g)
        (rawActive F c x g) (atGate F g).inverted).1
  | false =>
    have same := good_active F c u x g hg good
    have unchanged (v : Active) : shiftActive v (fun _ => false)=v := by
      funext m t; simp [shiftActive,toggleTwin]
    simp [mateHigh,hg,same,align_self,unchanged]

theorem paired_cross_loss (F : Formula n) (c : Colors n) (u x : Raw) :
    crossLoss F c x ≤ crossLoss F c (mate F c u x) +
      2*total (fun g => (marked F c u g).toNat) (gates F) := by
  have step := total_le (gates F) _ _ (fun g hg => gate_pair F c u x g hg)
  rw [total_add,total_mul] at step
  exact step

end RobustLift.Positive
