import PhysicalPnp.GroundReadoutGateCorruption
import PhysicalPnp.GroundReadoutTernaryCube

/-! An adaptive tester may choose a different majority-closed joint readout on
each branch. Its only observation at that node is membership of the supplied
exposed row in that readout. -/

namespace PhysicalPnp.GroundReadoutGateAdaptiveExact

open GroundReadoutGateSoundLower (Row Closed Valid criticalWord critical_valid)
open GroundReadoutGateCorruption (fault fault_invalid)

/-- Both subtrees may depend on the full preceding transcript, and each node
can use its own apparatus and hidden spins. -/
inductive Tree (b : ℕ) where
  | leaf (output : Bool)
  | query (R : Row b → Prop) (closed : Closed R) (yes no : Tree b)

namespace Tree

noncomputable def answer (R : Row b → Prop) (x : Row b) : Bool := @decide (R x) (Classical.propDecidable _)

@[simp] theorem answer_true (R : Row b → Prop) (x : Row b) : answer R x=true ↔ R x := by
  classical simp [answer]

noncomputable def run : Tree b → Row b → Bool
  | .leaf v,_ => v
  | .query R _ yes no,x => if answer R x then yes.run x else no.run x

def depth : Tree b → ℕ
  | .leaf _ => 0
  | .query _ _ yes no => max yes.depth no.depth+1

noncomputable def transcript : Tree b → Row b → List Bool
  | .leaf _,_ => []
  | .query R _ yes no,x =>
    let bit := answer R x
    bit :: (if bit then yes.transcript x else no.transcript x)

theorem transcript_length (t : Tree b) (x : Row b) : (t.transcript x).length ≤ t.depth := by
  induction t with
  | leaf => rfl
  | query R _ y n ihy ihn =>
    cases h : answer R x <;> simp only [transcript,depth,h,List.length_cons,ite_true,ite_false,
      Bool.false_eq_true,not_false_eq_true] <;> omega

theorem run_eq_of_transcript_eq (t : Tree b) (x y : Row b) (same : t.transcript x=t.transcript y) :
    t.run x=t.run y := by
  induction t with
  | leaf => rfl
  | query R _ yes no iy ino =>
    cases hx : answer R x <;> cases hy : answer R y <;>
      simp [transcript,hx,hy] at same <;> simp [run,hx,hy] <;> first | exact iy same | exact ino same

end Tree

open GroundReadoutTernaryCube (Cube Contains TernaryWord)

/-- A branch certificate keeps every legal completion and every single
corruption of a still-free block on the same answer. -/
structure Stable (sign : Fin b → Bool) (R : Row b → Prop) (before after : Cube b) (reply : Bool) : Prop where
  subset : after.free ⊆ before.free
  inside : ∀ w,Contains after w → Contains before w
  cost : before.free.card ≤ after.free.card+2
  legal : ∀ w,Contains after w → Tree.answer R (criticalWord sign w)=reply
  corrupted : ∀ w,Contains after w → ∀ i∈after.free,Tree.answer R (fault sign w i)=reply

private theorem answer_false (R : Row b → Prop) (x : Row b) : Tree.answer R x=false ↔ ¬R x := by
  classical simp [Tree.answer]

/-- All legal words in a cube pass, so the illegal median on every free
coordinate also passes. Every legal neighbor that changes just that free
coordinate remains in the cube. -/
theorem full_slice (sign : Fin b → Bool) (R : Row b → Prop) (closed : Closed R) (c : Cube b)
    (all : ∀ w,Contains c w → R (criticalWord sign w)) (w : TernaryWord b) (hw : Contains c w)
    (i : Fin b) (hi : i∈c.free) : R (fault sign w i) := by
  by_contra no
  obtain ⟨v,apart,rejected⟩ := GroundReadoutGateCorruption.loss_neighbor sign R closed w i (all w hw) no
  apply rejected (all v ?_)
  intro j hj
  have ne : j≠i := fun eq => hj (eq ▸ hi)
  exact (apart.2 j ne).symm.trans (hw j hj)

/-- If a legal completion fails, two literal-port values certify that failure.
Fixing their blocks preserves the negative answer after a corruption anywhere
else. The positive branch keeps every free block. -/
theorem branch (sign : Fin b → Bool) (R : Row b → Prop) (closed : Closed R) (c : Cube b)
    (live : c.free.Nonempty) : ∃ reply d,Stable sign R c d reply := by
  classical
  by_cases all : ∀ w,Contains c w → R (criticalWord sign w)
  · exact ⟨true,c,Finset.Subset.refl _,fun _ h => h,by omega,
      fun w hw => (Tree.answer_true ..).mpr (all w hw),
      fun w hw i hi => (Tree.answer_true ..).mpr (full_slice sign R closed c all w hw i hi)⟩
  · push_neg at all
    obtain ⟨w,hw,no⟩ := all
    obtain ⟨i,_⟩ := live
    letI : Nonempty (Fin b × Fin 3) := ⟨(i,0)⟩
    obtain ⟨p,q,cert⟩ := GroundReadoutPairProjection.rejection_pair R closed (criticalWord sign w) no
    let pair : Finset (Fin b) := {p.1,q.1}
    let d : Cube b := ⟨w,c.free \ pair⟩
    have smaller : d.free ⊆ c.free := Finset.sdiff_subset
    have excluded (j) (marked : j∈pair) : j∉d.free := fun h => (Finset.mem_sdiff.mp h).2 marked
    have pin (v) (hv : Contains d v) (s : Fin b × Fin 3) (marked : s.1∈pair) :
        criticalWord sign v s=criticalWord sign w s := by
      have same : v s.1 = w s.1 := hv _ (excluded _ marked)
      simp only [criticalWord,same]
    have away (v) (hv : Contains d v) (j) (hj : j∈d.free) (s : Fin b × Fin 3) (marked : s.1∈pair) :
        fault sign v j s=criticalWord sign w s := by
      have ne : s.1≠j := fun eq => excluded _ marked (eq ▸ hj)
      simpa only [fault,if_neg ne] using pin v hv s marked
    have denied (x : Row b) (hp : x p=criticalWord sign w p) (hq : x q=criticalWord sign w q) : ¬R x :=
      fun rx => (cert x rx).elim (fun neq => neq hp) (fun neq => neq hq)
    have hp : p.1∈pair := by simp [pair]
    have hq : q.1∈pair := by simp [pair]
    refine ⟨false,d,smaller,?_,?_,?_,?_⟩
    · exact fun v hv j hj => (hv j (fun h => hj (smaller h))).trans (hw j hj)
    · have bound : c.free.card≤d.free.card+pair.card := Finset.card_le_card_sdiff_add_card
      have two : pair.card≤2 := Finset.card_le_two
      omega
    · exact fun v hv => (answer_false ..).mpr (denied _ (pin v hv p hp) (pin v hv q hq))
    · exact fun v hv j hj => (answer_false ..).mpr (denied _ (away v hv j hj p hp) (away v hv j hj q hq))

theorem collision_in (sign : Fin b → Bool) (t : Tree b) (c : Cube b) (room : 2*t.depth<c.free.card) :
    ∃ w : TernaryWord b, ∃ i∈c.free, Contains c w ∧
      t.transcript (criticalWord sign w)=t.transcript (fault sign w i) := by
  induction t generalizing c with
  | leaf out =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by simpa [Tree.depth] using room)
    exact ⟨c.base,i,hi,GroundReadoutTernaryCube.contains_base c,rfl⟩
  | query R closed yes no iy ino =>
    have live : c.free.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨reply,d,keep⟩ := branch sign R closed c live
    have step (n) (hn : n≤max yes.depth no.depth) : 2*n<d.free.card := by
      have cost := keep.cost
      simp only [Tree.depth] at room
      omega
    cases reply
    · obtain ⟨w,i,hi,hw,same⟩ := ino d (step _ (Nat.le_max_right ..))
      refine ⟨w,i,keep.subset hi,keep.inside w hw,?_⟩
      simp only [Tree.transcript,keep.legal w hw,keep.corrupted w hw i hi,Bool.false_eq_true,ite_false,same]
    · obtain ⟨w,i,hi,hw,same⟩ := iy d (step _ (Nat.le_max_left ..))
      refine ⟨w,i,keep.subset hi,keep.inside w hw,?_⟩
      simp only [Tree.transcript,keep.legal w hw,keep.corrupted w hw i hi,ite_true,same]

theorem collision (sign : Fin b → Bool) (t : Tree b) (shallow : 2*t.depth<b) :
    ∃ w : TernaryWord b, ∃ i,t.transcript (criticalWord sign w)=t.transcript (fault sign w i) := by
  obtain ⟨w,i,_,_,same⟩ := collision_in sign t (GroundReadoutTernaryCube.full b)
    (by simpa [GroundReadoutTernaryCube.full] using shallow)
  exact ⟨w,i,same⟩

theorem exact_depth (sign : Fin b → Bool) (t : Tree b) (correct : ∀ x,t.run x=true ↔ Valid sign x) :
    b≤2*t.depth := by
  by_contra! shallow
  obtain ⟨w,i,same⟩ := collision sign t shallow
  have result := t.run_eq_of_transcript_eq _ _ same
  exact fault_invalid sign w i ((correct _).mp (result ▸ (correct _).mpr (critical_valid sign w)))

end PhysicalPnp.GroundReadoutGateAdaptiveExact
