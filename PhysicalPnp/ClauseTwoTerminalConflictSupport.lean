import PhysicalPnp.ClauseTwoTerminalContacts
import PhysicalPnp.ClauseWalshCharacters

/-! Physical rails retain their switch index and side, even when two
contacts have the same endpoints. A selected set has a binary graph boundary. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open ClauseSyndrome (Signal Choice reading)
open scoped symmDiff

abbrev Rail (P : Public) := Fin P.switches.length × Bool
abbrev Mask (P : Public) := Finset (Rail P)

def arc (P : Public) (e : Rail P) : Arc P.width :=
  let c := P.switches.get e.1
  if e.2 then c.right else c.left

def signal (P : Public) (e : Rail P) := edge (arc P e).src (arc P e).dst

/-- XOR incidence of selected physical records, retaining multiplicities by index. -/
def flux (P : Public) (u : Mask P) : Signal P.width :=
  Finset.univ.filter fun i => ParityQueries.reply u (Finset.univ.filter fun e=>i∈signal P e)

@[simp] theorem flux_zero (P : Public) : flux P ∅=∅ := by ext; simp [flux]

theorem flux_add (P : Public) (u v : Mask P) : flux P (u ∆ v)=flux P u ∆ flux P v := by
  ext i
  simp only [flux,Finset.mem_filter,Finset.mem_univ,true_and,ParityQueries.reply_symmDiff,Finset.mem_symmDiff]
  cases ParityQueries.reply u _ <;> cases ParityQueries.reply v _ <;> decide

@[simp] theorem flux_one (P : Public) (e : Rail P) : flux P {e}=signal P e := by
  ext i
  simp [flux,ParityQueries.reply_comm ({e} : Mask P),ParityQueries.reply_singleton]

def Safe (P : Public) (u : Mask P) := ∀j, ¬((j,false)∈u ∧ (j,true)∈u)

def choice (P : Public) (u : Mask P) (j : Fin P.switches.length) : Choice :=
  if (j,false)∈u then .left else if (j,true)∈u then .right else .off

def setting (P : Public) (u : Mask P) := (List.finRange P.switches.length).map (choice P u)

def piece {P : Public} (j : Fin P.switches.length) : Choice→Mask P
  | .off => ∅
  | .left => {(j,false)}
  | .right => {(j,true)}

private theorem piece_bit {P : Public} (j i : Fin P.switches.length) (b : Bool) (a : Choice) :
    (i,b)∈piece (P:=P) j a ↔ i=j ∧ a=(if b then .right else .left) := by
  cases b <;> cases a <;> simp [piece]

def selection (P : Public) (q : Fin P.switches.length→Choice) : List (Fin P.switches.length)→Mask P
  | [] => ∅
  | j::js => piece j (q j) ∆ selection P q js

theorem selection_bit (P : Public) (q : Fin P.switches.length→Choice) (js : List (Fin P.switches.length))
    (nd : js.Nodup) (j : Fin P.switches.length) (b : Bool) :
    (j,b)∈selection P q js ↔ j∈js ∧ q j=(if b then .right else .left) := by
  induction js with
  | nil => simp [selection]
  | cons i is ih =>
    have ⟨fresh,tail⟩:=List.nodup_cons.mp nd
    simp only [selection,Finset.mem_symmDiff,piece_bit,ih tail,List.mem_cons]
    by_cases eq:j=i <;> simp_all

theorem selected (P : Public) (u : Mask P) (ok : Safe P u) :
    selection P (choice P u) (List.finRange P.switches.length)=u := by
  ext p
  rcases p with ⟨i,b⟩
  rw [selection_bit _ _ _ (List.nodup_finRange _)]
  have h:=ok i
  cases b <;> by_cases a:(i,false)∈u <;> by_cases c:(i,true)∈u <;> simp_all [choice]

private theorem piece_flux (P : Public) (i : Fin P.switches.length) (a : Choice) :
    flux P (piece i a) = (P.switches.get i).sensor.read a := by
  cases a <;> simp [piece,signal,arc,Contact.sensor,ClauseSyndrome.Cell.read]

theorem selection_read (P : Public) (q : Fin P.switches.length→Choice) (ids : List (Fin P.switches.length)) :
    reading (ids.map fun i=>(P.switches.get i).sensor) (ids.map q)=some (flux P (selection P q ids)) := by
  induction ids with
  | nil => simp [selection,reading]
  | cons i is ih =>
    simp only [List.map_cons,selection,flux_add,piece_flux,reading,ih]
    rfl

private theorem original (P : Public) :
    (List.finRange P.switches.length).map (fun i=>(P.switches.get i).sensor)=P.board := by
  have src : (List.finRange P.switches.length).map P.switches.get=P.switches := by
    rw [←List.ofFn_id,List.map_ofFn]; exact List.ofFn_get _
  change ((List.finRange _).map (Contact.sensor ∘ P.switches.get))=P.board
  rw [←List.map_map,src]; rfl

theorem setting_read (P : Public) (u : Mask P) (ok : Safe P u) :
    reading P.board (setting P u)=some (flux P u) := by
  simpa only [original,selected P u ok,setting] using
    selection_read P (choice P u) (List.finRange P.switches.length)

private theorem read_length (cs : List (ClauseSyndrome.Cell r)) (ks : List Choice) (s : Signal r)
    (hit : reading cs ks=some s) : ks.length=cs.length := by
  induction cs generalizing ks s with
  | nil => cases ks <;> simp_all [reading]
  | cons c cs ih =>
    cases ks with
    | nil => simp [reading] at hit
    | cons k ks =>
      obtain ⟨v,ok,_⟩ := Option.map_eq_some_iff.mp hit
      simpa using ih ks v ok

theorem target_iff (P : Public) : P.target∈ClauseSyndrome.outputs P.board ↔
    ∃u : Mask P, Safe P u ∧ flux P u=P.target := by
  rw [ClauseSyndrome.reachable]
  constructor
  · rintro ⟨ks,hit⟩
    have len : ks.length=P.switches.length := by simpa [Public.board] using read_length _ _ _ hit
    let q (i : Fin P.switches.length) := ks.get (i.cast len.symm)
    let js := List.finRange P.switches.length
    have written : js.map q=ks := by
      apply List.ext_getElem
      · simp [js,len]
      · intro j hj hk; simp [js,q,List.get_eq_getElem]
    have same:=selection_read P q js
    rw [show js.map (fun i=>(P.switches.get i).sensor)=P.board from original _,written,hit] at same
    refine ⟨selection P q js,?_,(Option.some.inj same).symm⟩
    intro j both
    have L := (selection_bit P q js (List.nodup_finRange _) j false).mp both.1
    have R := (selection_bit P q js (List.nodup_finRange _) j true).mp both.2
    simp_all
  · rintro ⟨u,ok,h⟩; exact ⟨_,h ▸ setting_read P u ok⟩

end PhysicalPnp.ClauseTwoTerminal.Conflict
