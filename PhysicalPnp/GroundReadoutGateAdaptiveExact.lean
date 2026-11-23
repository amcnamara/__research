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

/-- An input has arbitrary Boolean triples at free sites and the prescribed
legal triples at the fixed sites. -/
def Ports (sign : Fin b → Bool) (c : Cube b) (x : Row b) : Prop :=
  ∀ p,p.1∉c.free → x p=criticalWord sign c.base p

theorem ports_word (sign : Fin b → Bool) (c : Cube b) (w : TernaryWord b) (hw : Contains c w) :
    Ports sign c (criticalWord sign w) := by
  intro p hp
  simp only [criticalWord,hw p.1 hp]

theorem ports_fault (sign : Fin b → Bool) (c : Cube b) (w : TernaryWord b) (hw : Contains c w)
    (i : Fin b) (hi : i∈c.free) : Ports sign c (fault sign w i) := by
  intro p hp
  have ne : p.1≠i := fun eq => hp (eq ▸ hi)
  simpa only [fault,if_neg ne] using ports_word sign c w hw p hp

/-- A rejected critical word supplies two actual port values. Keeping those
values fixed forces a negative answer even when all other free triples are
arbitrary Boolean inputs. -/
structure Negative (sign : Fin b → Bool) (R : Row b → Prop) (c d : Cube b) : Prop where
  subset : d.free ⊆ c.free
  inside : ∀ w,Contains d w → Contains c w
  cost : c.free.card ≤ d.free.card+2
  ports : ∀ x,Ports sign d x → Ports sign c x
  reject : ∀ x,Ports sign d x → ¬R x

theorem negative_cube (sign : Fin b → Bool) (R : Row b → Prop) (closed : Closed R) (c : Cube b)
    (live : c.free.Nonempty) (w : TernaryWord b) (hw : Contains c w) (no : ¬R (criticalWord sign w)) :
    ∃ d,Negative sign R c d := by
  classical
  obtain ⟨i,_⟩ := live
  letI : Nonempty (Fin b × Fin 3) := ⟨(i,0)⟩
  obtain ⟨p,q,cert⟩ := GroundReadoutPairProjection.rejection_pair R closed (criticalWord sign w) no
  let pair : Finset (Fin b) := {p.1,q.1}
  let d : Cube b := ⟨w,c.free \ pair⟩
  have smaller : d.free ⊆ c.free := Finset.sdiff_subset
  have excluded (j) (marked : j∈pair) : j∉d.free := fun h => (Finset.mem_sdiff.mp h).2 marked
  refine ⟨d,smaller,fun v hv j hj => (hv j (fun h => hj (smaller h))).trans (hw j hj),?_,?_,?_⟩
  · have bound : c.free.card≤d.free.card+pair.card := Finset.card_le_card_sdiff_add_card
    have two : pair.card≤2 := Finset.card_le_two
    omega
  · intro x hx a ha
    exact (hx a (fun h => ha (smaller h))).trans (ports_word sign c w hw a ha)
  · intro x hx rx
    exact (cert x rx).elim (fun ne => ne (hx p (excluded _ (by simp [pair]))))
      (fun ne => ne (hx q (excluded _ (by simp [pair]))))

theorem branch (sign : Fin b → Bool) (R : Row b → Prop) (closed : Closed R) (c : Cube b)
    (live : c.free.Nonempty) : ∃ reply d,Stable sign R c d reply := by
  classical
  by_cases all : ∀ w,Contains c w → R (criticalWord sign w)
  · exact ⟨true,c,Finset.Subset.refl _,fun _ h => h,by omega,
      fun w hw => (Tree.answer_true ..).mpr (all w hw),
      fun w hw i hi => (Tree.answer_true ..).mpr (full_slice sign R closed c all w hw i hi)⟩
  · push_neg at all
    obtain ⟨w,hw,no⟩ := all
    obtain ⟨d,keep⟩ := negative_cube sign R closed c live w hw no
    exact ⟨false,d,keep.subset,keep.inside,keep.cost,
      fun v hv => (answer_false ..).mpr (keep.reject _ (ports_word sign d v hv)),
      fun v hv i hi => (answer_false ..).mpr (keep.reject _ (ports_fault sign d v hv i hi))⟩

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

private def plant (sign : Fin b → Bool) (base : TernaryWord b) (i : Fin b)
    (u : GroundReadoutGate.Triple) (p : Fin b × Fin 3) := if p.1=i then u p.2 else criticalWord sign base p

private theorem plant_ports (sign : Fin b → Bool) (c : Cube b) (i : Fin b) (hi : i∈c.free)
    (u : GroundReadoutGate.Triple) : Ports sign c (plant sign c.base i u) := by
  intro p hp
  exact if_neg (show p.1≠i from fun eq => hp (eq ▸ hi))

private theorem plant_valid (sign : Fin b → Bool) (base : TernaryWord b) (i : Fin b)
    (u : GroundReadoutGate.Triple) : Valid sign (plant sign base i u) ↔ GroundReadoutGate.gate (sign i) u=true := by
  constructor
  · intro h
    simpa [plant] using h i
  · intro h j
    by_cases same : j=i
    · simpa [plant,same] using h
    · simpa [plant,same] using critical_valid sign base j

private theorem plant_middle (sign : Fin b → Bool) (base : TernaryWord b) (i : Fin b)
    (u v w : GroundReadoutGate.Triple) :
    plant sign base i (SignedGroundMedian.combine SignedGroundMedian.middle u v w) =
      SignedGroundMedian.combine SignedGroundMedian.middle (plant sign base i u) (plant sign base i v)
        (plant sign base i w) := by
  funext p
  by_cases same : p.1=i <;> simp [plant,same,SignedGroundMedian.combine,SignedGroundMedian.middle]

/-- Flipping either possible leaf label still cannot test the entire signed
OR graph with one majority-closed relation. Both the graph and its complement
have a forbidden majority. -/
private theorem two_labels (s : Bool) (r : GroundReadoutGate.Predicate) (closed : GroundReadoutGate.Closed r)
    (yes no : Bool) (correct : ∀ u,(if r u then yes else no)=GroundReadoutGate.gate s u) : False := by
  have opposite : ∀ a : Bool, ¬GroundReadoutGate.Closed (fun u => !(GroundReadoutGate.gate a u)) := by
    unfold GroundReadoutGate.Closed
    decide
  by_cases same : yes=no
  · subst no
    have good : ∀ a : Bool,GroundReadoutGate.gate a (GroundReadoutGateError.critical a 0)=true := by decide
    have bad : ∀ a : Bool,GroundReadoutGate.gate a (GroundReadoutGateError.critical a 3)=false := by decide
    have y := correct (GroundReadoutGateError.critical s 0)
    have n := correct (GroundReadoutGateError.critical s 3)
    simp only [ite_self,good,bad] at y n
    exact Bool.noConfusion (y.symm.trans n)
  · cases yes <;> cases no
    · contradiction
    · have eq : r=fun u => !(GroundReadoutGate.gate s u) := by
        funext u
        rw [←correct u]
        cases r u <;> rfl
      exact opposite s (eq ▸ closed)
    · have eq : r=GroundReadoutGate.gate s := by
        funext u
        rw [←correct u]
        cases r u <;> rfl
      exact GroundReadoutGate.not_closed_gate s (eq ▸ closed)
    · contradiction

private theorem no_last (sign : Fin b → Bool) (c : Cube b) (i : Fin b) (hi : i∈c.free)
    (R : Row b → Prop) (closed : Closed R) (yes no : Bool)
    (correct : ∀ x,Ports sign c x → ((if Tree.answer R x then yes else no)=true ↔ Valid sign x)) : False := by
  let r (u) := Tree.answer R (plant sign c.base i u)
  have cr : GroundReadoutGate.Closed r := by
    intro u v w hu hv hw
    apply (Tree.answer_true ..).mpr
    rw [plant_middle]
    exact closed _ _ _ ((Tree.answer_true ..).mp hu) ((Tree.answer_true ..).mp hv) ((Tree.answer_true ..).mp hw)
  exact two_labels (sign i) r cr yes no fun u => Bool.eq_iff_iff.mpr
    ((correct _ (plant_ports sign c i hi u)).trans (plant_valid sign c.base i u))

private theorem zero_leaf (t : Tree b) (h : t.depth=0) : ∃ out,t=.leaf out := by
  cases t with
  | leaf out => exact ⟨out,rfl⟩
  | query => simp [Tree.depth] at h

/-- With even one free Boolean triple, at least two answers are necessary. -/
theorem last_gate (sign : Fin b → Bool) (t : Tree b) (c : Cube b) (live : c.free.Nonempty)
    (correct : ∀ x,Ports sign c x → (t.run x=true ↔ Valid sign x)) : 2≤t.depth := by
  obtain ⟨i,hi⟩ := live
  cases t with
  | leaf out =>
    exact (no_last sign c i hi (fun _ => True) (fun _ _ _ _ _ _ => trivial) out out
      (fun x hx => by simpa only [ite_self,Tree.run] using correct x hx)).elim
  | query R closed yes no =>
    by_contra! short
    simp only [Tree.depth] at short
    obtain ⟨y,rfl⟩ := zero_leaf yes (by omega)
    obtain ⟨n,rfl⟩ := zero_leaf no (by omega)
    exact no_last sign c i hi R closed y n (fun x hx => by simpa only [Tree.run] using correct x hx)

theorem sharp_on (sign : Fin b → Bool) (t : Tree b) (c : Cube b) (live : c.free.Nonempty)
    (correct : ∀ x,Ports sign c x → (t.run x=true ↔ Valid sign x)) : c.free.card+2≤2*t.depth := by
  classical
  induction t generalizing c with
  | leaf out => have small := last_gate sign (.leaf out) c live correct; simp [Tree.depth] at small
  | query R closed yes no iy ino =>
    by_cases all : ∀ w,Contains c w → R (criticalWord sign w)
    · have enough : c.free.card≤2*yes.depth := by
        by_contra! small
        obtain ⟨w,i,hi,hw,same⟩ := collision_in sign yes c small
        have g := (correct _ (ports_word sign c w hw)).mpr (critical_valid sign w)
        have bad := (correct _ (ports_fault sign c w hw i hi)).mp
        have pos := (Tree.answer_true ..).mpr (all w hw)
        have posBad := (Tree.answer_true ..).mpr (full_slice sign R closed c all w hw i hi)
        simp only [Tree.run,pos,posBad,ite_true] at g bad
        exact fault_invalid sign w i (bad ((yes.run_eq_of_transcript_eq _ _ same) ▸ g))
      simp only [Tree.depth]
      omega
    · push_neg at all
      obtain ⟨w,hw,notR⟩ := all
      obtain ⟨d,keep⟩ := negative_cube sign R closed c live w hw notR
      have cost := keep.cost
      by_cases rest : d.free.Nonempty
      · have smaller (x) (hx : Ports sign d x) : no.run x=true ↔ Valid sign x := by
          have off := (answer_false ..).mpr (keep.reject _ hx)
          simpa only [Tree.run,off,Bool.false_eq_true,ite_false] using correct x (keep.ports x hx)
        have bound := ino d rest smaller
        simp only [Tree.depth]
        omega
      · have empty : d.free.card=0 := by
          simpa only [Finset.card_eq_zero] using Finset.not_nonempty_iff_eq_empty.mp rest
        have two := last_gate sign (.query R closed yes no) c live correct
        omega

/-- A nonempty family requires one final query beyond the two-block
certificate bound. The convention at zero gates permits an accepting leaf. -/
theorem sharp_depth (sign : Fin b → Bool) (t : Tree b) (nonempty : 0<b)
    (correct : ∀ x,t.run x=true ↔ Valid sign x) : 1+(b+1)/2 ≤ t.depth := by
  have live : (GroundReadoutTernaryCube.full b).free.Nonempty := by
    apply Finset.card_pos.mp
    simpa [GroundReadoutTernaryCube.full] using nonempty
  have h := sharp_on sign t _ live (fun x _ => correct x)
  simp [GroundReadoutTernaryCube.full] at h
  omega

/-- Every kept word and every fault on a kept free index follows the same
complete transcript. Only negative replies can consume free coordinates. -/
structure Common (sign : Fin b → Bool) (t : Tree b) (c d : Cube b) (path : List Bool) : Prop where
  subset : d.free ⊆ c.free
  inside : ∀ w,Contains d w → Contains c w
  cost : c.free.card≤d.free.card+2*path.count false
  legal : ∀ w,Contains d w → t.transcript (criticalWord sign w)=path
  corrupted : ∀ w,Contains d w → ∀ i∈d.free,t.transcript (fault sign w i)=path

theorem common_leaf (sign : Fin b → Bool) (t : Tree b) (c : Cube b) : ∃ d path,Common sign t c d path := by
  classical
  induction t generalizing c with
  | leaf out => exact ⟨c,[],Finset.Subset.refl _,fun _ h => h,by simp,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | query R closed yes no iy ino =>
    by_cases live : c.free.Nonempty
    · by_cases all : ∀ w,Contains c w → R (criticalWord sign w)
      · obtain ⟨d,path,go⟩ := iy c
        refine ⟨d,true::path,go.subset,go.inside,by simpa using go.cost,?_,?_⟩
        · intro w hw
          have hit := (Tree.answer_true ..).mpr (all w (go.inside w hw))
          simp only [Tree.transcript,hit,ite_true,go.legal w hw]
        · intro w hw i hi
          have hit := (Tree.answer_true ..).mpr (full_slice sign R closed c all w (go.inside w hw) i (go.subset hi))
          simp only [Tree.transcript,hit,ite_true,go.corrupted w hw i hi]
      · push_neg at all
        obtain ⟨v,hv,bad⟩ := all
        obtain ⟨d,keep⟩ := negative_cube sign R closed c live v hv bad
        obtain ⟨e,path,go⟩ := ino d
        refine ⟨e,false::path,fun _ h => keep.subset (go.subset h),fun w h => keep.inside w (go.inside w h),?_,?_,?_⟩
        · have first := keep.cost
          have rest := go.cost
          simp only [List.count_cons_self]
          omega
        · intro w hw
          have miss := (answer_false ..).mpr (keep.reject _ (ports_word sign d w (go.inside w hw)))
          simp only [Tree.transcript,miss,Bool.false_eq_true,ite_false,go.legal w hw]
        · intro w hw i hi
          have miss := (answer_false ..).mpr (keep.reject _ (ports_fault sign d w (go.inside w hw) i (go.subset hi)))
          simp only [Tree.transcript,miss,Bool.false_eq_true,ite_false,go.corrupted w hw i hi]
    · let path := (Tree.query R closed yes no).transcript (criticalWord sign c.base)
      refine ⟨c,path,Finset.Subset.refl _,fun _ h => h,by omega,?_,fun _ _ i hi => (live ⟨i,hi⟩).elim⟩
      intro w hw
      have only : w=c.base := funext fun i => hw i (fun hi => live ⟨i,hi⟩)
      exact only ▸ rfl

/-- Even unbounded affirmative testing cannot replace negative information:
some valid critical input to an exact tester receives at least ceil(b/2)
negative answers on its actual path. -/
theorem negative_replies (sign : Fin b → Bool) (t : Tree b) (correct : ∀ x,t.run x=true ↔ Valid sign x) :
    ∃ w : TernaryWord b,b≤2*(t.transcript (criticalWord sign w)).count false := by
  obtain ⟨d,path,keep⟩ := common_leaf sign t (GroundReadoutTernaryCube.full b)
  have hw := GroundReadoutTernaryCube.contains_base d
  have empty : ¬d.free.Nonempty := by
    rintro ⟨i,hi⟩
    have trace := (keep.legal d.base hw).trans (keep.corrupted d.base hw i hi).symm
    have equal := t.run_eq_of_transcript_eq _ _ trace
    exact fault_invalid sign d.base i ((correct _).mp (equal ▸ (correct _).mpr (critical_valid sign d.base)))
  refine ⟨d.base,?_⟩
  rw [keep.legal d.base hw]
  simpa [GroundReadoutTernaryCube.full,Finset.not_nonempty_iff_eq_empty.mp empty] using keep.cost

end PhysicalPnp.GroundReadoutGateAdaptiveExact
