import PhysicalPnp.ClauseTwoTerminalReplicaPanel
import PhysicalPnp.ClauseSyndromeReplicaColor

/-! A public binary two-terminal file for the number of proper two-colorings
of a three-uniform hypergraph modulo three. A fresh contact meets the
two-terminal demand in precisely one setting. Every original path contact
is copied twice and may be switched off in the supplied feasible word. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaColor

open ClauseSyndrome
open scoped symmDiff

abbrev Triple (r : ℕ) := Fin r × Fin r × Fin r

private def old (i : Fin r) : Fin (r+3) := ⟨i.val+3,by omega⟩
private def fresh (i : Fin 3) : Fin (r+3) := ⟨i.val,by omega⟩

private theorem old_inj : Function.Injective (old (r:=r)) := by
  intro a b h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem fresh_inj : Function.Injective (fresh (r:=r)) :=
  fun _ _ h=>Fin.ext (congrArg (fun i : Fin (r+3)=>i.val) h)

private def liftSignal (s : Signal r) : Signal (r+3) := s.image old
private def liftCell (c : Cell r) : Cell (r+3) := ⟨liftSignal c.left,liftSignal c.right⟩

private theorem lift_add (s t : Signal r) : liftSignal (s ∆ t)=liftSignal s ∆ liftSignal t :=
  Finset.image_symmDiff _ _ old_inj

private theorem lift_count (cs : List (Cell r)) (t : Signal r) :
    Replica.count (cs.map liftCell) (liftSignal t)=Replica.count cs t := by
  induction cs generalizing t with
  | nil => simp [Replica.count,liftSignal]
  | cons c cs ih =>
    simp only [List.map_cons,Replica.count,liftCell,←lift_add,ih]

private theorem misses (s : Signal r) : fresh (r:=r) 0 ∉ liftSignal s := by
  rintro h
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
  have v:=congrArg Fin.val eq
  change j.val+3=0 at v
  omega

private theorem outside (cs : List (Cell r)) (t : Signal (r+3)) (h : fresh 0∈t) :
    Replica.count (cs.map liftCell) t=0 := by
  induction cs generalizing t with
  | nil=>simp [Replica.count,Finset.ne_empty_of_mem h]
  | cons c cs ih=>
    have keep (s : Signal r) : fresh 0∈liftSignal s ∆ t :=
      Finset.mem_symmDiff.mpr (Or.inr ⟨h,misses s⟩)
    simp only [List.map_cons,Replica.count,liftCell,ih _ h,ih _ (keep _),add_zero]

private def contact (e : Triple r) : Contact (r+3) :=
  ⟨⟨old e.1,old e.2.1⟩,⟨old e.2.1,old e.2.2⟩⟩

private theorem contact_sensor (e : Triple r) :
    (contact e).sensor=liftCell (Replica.Color.path e) := by
  simp [contact,Contact.sensor,liftCell,Replica.Color.path,edge,liftSignal,Finset.image_symmDiff _ _ old_inj]

/-- The visible source and sink are fresh sites zero and one. The alternate
rail of the terminal switch connects sites one and two. -/
private def terminal (r : ℕ) : Contact (r+3) :=
  ⟨⟨fresh 0,fresh 1⟩,⟨fresh 1,fresh 2⟩⟩

private def contacts (es : List (Triple r)) := es.map contact ++ es.map contact

def panel (es : List (Triple r)) : Public :=
  ⟨r+3,fresh 0,fresh 1,terminal r::contacts es⟩

def file (es : List (Triple r)) : Word := Codec.encode (panel es)

/-- The same explicit recipe works for every hypergraph, including those
for which the number of proper colorings vanishes. -/
def setting (es : List (Triple r)) : List Choice :=
  .left :: List.replicate (contacts es).length .off

def pins (es : List (Triple r)) : List Pins.Row := (setting es).map Pins.mark

def ProperPaths (es : List (Triple r)) := ∀e∈es,e.1≠e.2.1 ∧ e.2.1≠e.2.2

theorem proper (es : List (Triple r)) (ok : ProperPaths es) : (panel es).proper=true := by
  have dist (a b : Fin 3) (h : a≠b) : fresh (r:=r) a≠fresh b := fresh_inj.ne h
  have good (c : Contact (r+3)) (hc : c∈contacts es) :
      (c.left.src != c.left.dst && c.right.src != c.right.dst)=true := by
    obtain ⟨e,he,rfl⟩ : ∃ e∈es,contact e=c := by simpa [contacts] using hc
    simpa [contact] using And.intro (old_inj.ne (ok e he).1) (old_inj.ne (ok e he).2)
  have ends := dist 0 1 (by decide)
  have next := dist 1 2 (by decide)
  simp [Public.proper,panel,terminal,ends,next,List.all_eq_true]
  simpa using good

private theorem switched_off (cs : List (Cell r)) :
    reading cs (List.replicate cs.length .off)=some ∅ := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [reading,List.replicate_succ,ih,Cell.read]

theorem known (es : List (Triple r)) :
    reading (panel es).board (setting es)=some (panel es).target := by
  have h:=switched_off ((contacts es).map Contact.sensor)
  simp only [List.length_map] at h
  simp [panel,Public.board,setting,reading,h,Public.target,terminal,Contact.sensor,Cell.read]

theorem known_pins (es : List (Triple r)) : Pins.Common (panel es) (pins es) := by
  refine ⟨Option.isSome_iff_exists.mpr ⟨setting es,(Pins.local_iff ..).mpr rfl⟩,?_⟩
  simpa only [pins,Pins.flux_marked] using known es

theorem shared (es : List (Triple r)) (ok : ProperPaths es) : Pins.Shared (file es) :=
  ⟨panel es,Codec.roundtrip _,proper es ok,pins es,known_pins es⟩

private theorem sensor_rows (es : List (Triple r)) :
    (contacts es).map Contact.sensor=(Replica.copies (Replica.Color.triples es) 2).map liftCell := by
  simp [contacts,Replica.copies,Replica.Color.triples,List.map_map,Function.comp_def,contact_sensor]

theorem volume_eq (es : List (Triple r)) :
    ReplicaFiles.volume (file es)=Replica.count (Replica.copies (Replica.Color.triples es) 2) ∅ := by
  let cs:=Replica.copies (Replica.Color.triples es) 2
  let target : Signal (r+3) := edge (fresh 0) (fresh 1)
  let other : Signal (r+3) := edge (fresh 1) (fresh 2)
  have neq (i j : Fin 3) (h : i≠j) : fresh (r:=r) i≠fresh j := fresh_inj.ne h
  have ht : fresh 0∈target := by simp [target,edge,Finset.mem_symmDiff,neq 0 1 (by decide)]
  have ho : fresh 0∉other := by simp [other,edge,Finset.mem_symmDiff,neq 0 1 (by decide),neq 0 2 (by decide)]
  have he : fresh 0∈other ∆ target := Finset.mem_symmDiff.mpr (Or.inr ⟨ht,ho⟩)
  have zero := lift_count cs ∅
  simp only [liftSignal,Finset.image_empty] at zero
  simp only [file,ReplicaFiles.volume,Codec.roundtrip]
  change Replica.count ((terminal r).sensor::(contacts es).map Contact.sensor) target=_
  rw [sensor_rows,Replica.count]
  change Replica.count (cs.map liftCell) target+Replica.count (cs.map liftCell) (target ∆ target)+
    Replica.count (cs.map liftCell) (other ∆ target)=_
  rw [symmDiff_self,outside _ _ ht,outside _ _ he,zero_add,add_zero]
  exact zero

theorem color_count (es : List (Triple r)) :
    (2:ZMod 3)^r*(ReplicaFiles.volume (file es):ZMod 3)=((Replica.Color.properColors es).card:ZMod 3) := by
  rw [volume_eq,Replica.Color.color_count]

theorem geometry (es : List (Triple r)) : (panel es).width=r+3 ∧
    (panel es).switches.length=2*es.length+1 ∧ (panel es).target.card=2 := by
  refine ⟨rfl,by simp [panel,contacts,two_mul],edge_two _ _ (fresh_inj.ne (by decide))⟩

theorem file_size (es : List (Triple r)) :
    (file es).length≤3*(r+3)+2+(4*(r+3)+1)*(2*es.length+1) := by
  have size:=Codec.size (panel es)
  simpa [file,panel,contacts,two_mul] using size

/-- Two distinct proper triples share one junction or a full rail. Both
files have eight junctions, five contacts, and the same known word. -/
def examplePaths (shareRail : Bool) : List (Triple 5) :=
  [(0,1,3),if shareRail then (0,1,4) else (4,0,2)]

theorem example_file_lengths : (file (examplePaths true)).length=(file (examplePaths false)).length := by
  decide +kernel

theorem examples (b : Bool) :
    ProperPaths (examplePaths b) ∧ Pins.Shared (file (examplePaths b)) ∧
    pins (examplePaths b)=pins (examplePaths false) ∧
    ReplicaFiles.volume (file (examplePaths b))=(if b then 13 else 9) ∧
    (Replica.Color.properColors (examplePaths b)).card=(if b then 20 else 18) := by
  have h : ProperPaths (examplePaths b) := by
    cases b <;> intro e he <;> simp [examplePaths] at he <;> rcases he with rfl|rfl <;> decide
  refine ⟨h,shared _ h,by cases b <;> rfl,?_,?_⟩
  · rw [volume_eq]
    cases b <;> decide +kernel
  · cases b <;> decide +kernel

end PhysicalPnp.ClauseTwoTerminal.ReplicaColor
