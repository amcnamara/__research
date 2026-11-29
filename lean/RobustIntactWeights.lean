import IntactFrameSums
import RobustPositivePartition

/-! Absolute homogeneous crossing weights at a prescribed intact logical record. -/
namespace RobustLift.Positive
open RobustLift
open IndependentBlockSum (product)

def relative (v : WireValues n) (k : Wire n) := v k ^^ v .zero
def gateAtom (F : Formula n) (a b : Nat) (v : WireValues n) (g : GateID n) (h : Fin 6 → Bool) :=
  homogeneous a b 16 (crossCharge (normal h (fun m => v (label F (g,m)))) (atGate F g).inverted)

def gatePolynomial (a b : Nat) (err : Bool) :=
  if err then 32*homogeneous a b 16 6+32*homogeneous a b 16 10
  else 8*homogeneous a b 16 4+48*homogeneous a b 16 8+8*homogeneous a b 16 12

private theorem pref_truth : ∀ (r x y z inv : Bool),
    oddFour (preference (normal (fun _ => false) (wireSlopes r x y z)) inv)=gateError x y z inv := by decide

theorem relative_slopes (F : Formula n) (v : WireValues n) (g : GateID n) :
    (fun m => v (label F (g,m))) =
      wireSlopes (v .zero) (relative v (atGate F g).x) (relative v (atGate F g).y) (relative v (atGate F g).z) := by
  funext m
  have cancel : ∀ a b : Bool, (a ^^ (b ^^ a))=b := by decide
  have cs : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases cs m with e|e|e|e|e|e <;> subst m <;> simp [wireSlopes,six,relative,label,signal,cancel]

theorem gate_record_sum (F : Formula n) (a b : Nat) (v : WireValues n) (g : GateID n) :
    total (fun h => gateAtom F a b v g (useSix h)) highAlphabet =
      gatePolynomial a b (gateError (relative v (atGate F g).x) (relative v (atGate F g).y)
        (relative v (atGate F g).z) (atGate F g).inverted) := by
  let d := fun m => v (label F (g,m))
  let base := normal (fun _ => false) d
  have changeHigh (h : Fin 6 → Bool) : shiftActive base h=normal h d := by
    funext m t
    simp only [shiftActive,base,normal,toggleTwin,pair,Bool.false_xor]
    change (_,d m ^^ h m)=(_,h m ^^ d m)
    rw [Bool.xor_comm (d m)]
  have truth : oddFour (preference base (atGate F g).inverted)=
      gateError (relative v (atGate F g).x) (relative v (atGate F g).y)
        (relative v (atGate F g).z) (atGate F g).inverted := by
    simp only [base,d,relative_slopes,pref_truth]
  have localSum := literal_gate_sum base (atGate F g).inverted (homogeneous a b 16)
  simpa only [highAlphabet,total_map,use_capture,gateAtom,changeHigh,d,truth,gatePolynomial] using localSum

private theorem cross_cap (w : Active) (inv : Bool) : crossCharge w inv≤16 := by
  rw [charge_from_preference]
  generalize preference w inv=p
  obtain ⟨a,b,c,d⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem sum_cap (xs : List α) (f : α → Nat) (cap : Nat) (h : ∀ k ∈ xs, f k≤cap) :
    total f xs≤cap*xs.length := by simpa only [total_const] using total_le xs f (fun _ => cap) h

theorem homogeneous_product (a b cap : Nat) (ks : List α) (f : α → Nat) (hf : ∀ k ∈ ks, f k≤cap) :
    product (ks.map (fun k => homogeneous a b cap (f k)))=
      homogeneous a b (cap*ks.length) (total f ks) := by
  induction ks with
  | nil => simp [product,homogeneous,total]
  | cons k ks ih =>
    have term := hf k (by simp)
    have inside := fun x (hx : x ∈ ks) => hf x (List.mem_cons_of_mem k hx)
    have rest := sum_cap ks f cap inside
    rw [List.map_cons,product,ih inside]
    simp only [homogeneous,List.length_cons,Nat.mul_succ,total]
    rw [show cap*ks.length+cap-(f k+total f ks)=(cap-f k)+(cap*ks.length-total f ks) by omega,
      Nat.pow_add,Nat.pow_add]
    ac_rfl

def fixedGates (F : Formula n) (a b : Nat) (v : WireValues n) (h : GateHighs n) :=
  product ((gates F).map (fun g => gateAtom F a b v g (h g)))

def cleanPower (F : Formula n) (c : Colors n) (b : Nat) := b^((rows F c).length-16*(gates F).length)

theorem intact_atom (F : Formula n) (c : Colors n) (a b : Nat) (w : Raw) (clean : cleanLoss F c w=0) :
    rawMass F c a b w = cleanPower F c b * fixedGates F a b (wireBit F c w) (gateHigh F c w) := by
  let f := fun g => crossCharge (rawActive F c w g) (atGate F g).inverted
  have gateWeights : fixedGates F a b (wireBit F c w) (gateHigh F c w)=
      product ((gates F).map (fun g => homogeneous a b 16 (f g))) := by
    apply congrArg product; apply List.map_congr_left; intro g hg
    simp only [gateAtom,f,clean_active_model F c w g hg clean]
  have cap (g : GateID n) (_ : g ∈ gates F) : f g≤16 := cross_cap _ _
  have rest := sum_cap (gates F) f 16 cap
  have count := printed_length F c
  rw [gateWeights,homogeneous_product _ _ _ _ _ cap,rawMass,full_loss,clean,Nat.zero_add]
  change a^(total f (gates F))*b^((rows F c).length-total f (gates F))=_
  have split : (rows F c).length-total f (gates F) =
      ((rows F c).length-16*(gates F).length)+(16*(gates F).length-total f (gates F)) := by omega
  rw [split,Nat.pow_add]
  unfold cleanPower homogeneous
  ac_rfl

theorem frame_atom (F : Formula n) (c : Colors n) (a b : Nat) (w : Raw) (v : WireValues n) (h : GateHighs n)
    (clean : syndrome F c w=zeroMask F c) (hit : sameFrame F c w v h=true) :
    rawMass F c a b w=cleanPower F c b*fixedGates F a b v h := by
  have zero : cleanLoss F c w=0 := by rw [←syndrome_cost,clean,zero_pop]
  rw [intact_atom F c a b w zero]
  apply congrArg _; apply congrArg product; apply List.map_congr_left
  intro g hg
  obtain ⟨wiresHit,highsHit⟩ := Bool.and_eq_true_iff.mp hit
  have val (m : Fin 6) : wireBit F c w (label F (g,m))=v (label F (g,m)) :=
    beq_iff_eq.mp (List.all_eq_true.mp wiresHit _ ((mem_firsts ..).mpr
      (List.mem_map.mpr ⟨(g,m),occ_mem F g hg m,rfl⟩)))
  have high : gateHigh F c w g=h g :=
    funext (fun m => beq_iff_eq.mp (List.all_eq_true.mp highsHit (g,m) (occ_mem F g hg m)))
  simp only [gateAtom,funext val,high]

end RobustLift.Positive
