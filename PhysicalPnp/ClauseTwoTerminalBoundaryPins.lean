import PhysicalPnp.ClauseTwoTerminalRaw
import PhysicalPnp.ClauseSyndromeWork

/-! Cut the four endpoint connections of each switch. One side reads only
the four private bits of each switch. The other routes the bits by the
public addresses and checks junction parities. A common accepted boundary
word recovers a simultaneous setting on the original public panel. -/
namespace PhysicalPnp.ClauseTwoTerminal.Pins

open ClauseSyndrome (Signal Choice Counted reading outputs reachable)
open scoped symmDiff

structure Row where
  first : Bool
  second : Bool
  third : Bool
  fourth : Bool
deriving DecidableEq, Repr

def mark : Choice→Row
  | .off=>⟨false,false,false,false⟩
  | .left=>⟨true,true,false,false⟩
  | .right=>⟨false,false,true,true⟩

def readRow : Row→Option Choice
  | ⟨false,false,false,false⟩=>some .off
  | ⟨true,true,false,false⟩=>some .left
  | ⟨false,false,true,true⟩=>some .right
  | _=>none

@[simp] theorem read_mark (a : Choice) : readRow (mark a)=some a := by cases a <;> rfl

theorem marked (z : Row) (a : Choice) : readRow z=some a ↔ z=mark a := by
  rcases z with ⟨b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def localRead : List Row→Counted (Option (List Choice))
  | []=>⟨some [],0⟩
  | z::zs=>
    match readRow z with
    | none=>⟨none,1⟩
    | some a=>
      let rest:=localRead zs
      ⟨rest.value.map (a::·),rest.calls+1⟩

theorem local_iff (zs : List Row) (ks : List Choice) :
    (localRead zs).value=some ks ↔ zs=ks.map mark := by
  constructor
  · induction zs generalizing ks with
    | nil=>intro ok; cases ks <;> simp_all [localRead]
    | cons z zs ih=>
      intro ok
      cases h : readRow z with
      | none=>simp [localRead,h] at ok
      | some a=>
        obtain ⟨as,p,rfl⟩:=Option.map_eq_some_iff.mp (by simpa only [localRead,h] using ok)
        rw [(marked ..).mp h,ih as p,List.map_cons]
  · rintro rfl
    induction ks with
    | nil=>rfl
    | cons k ks ih=>simp [localRead,read_mark,ih]

private def pulse (i : Fin r) (v : Bool) : Signal r := if v then {i} else ∅

def rowParity (c : Contact r) (z : Row) := (pulse c.left.src z.first ∆ pulse c.left.dst z.second) ∆
    (pulse c.right.src z.third ∆ pulse c.right.dst z.fourth)

@[simp] theorem legal_parity (c : Contact r) (a : Choice) : rowParity c (mark a)=c.sensor.read a := by
  cases a <;> simp [rowParity,mark,pulse,Contact.sensor,ClauseSyndrome.Cell.read,edge]

/-- Count pin visits on every available four-address record, regardless of
whether the pattern of pin values is locally allowed. -/
def flux : List (Contact r)→List Row→Counted (Option (Signal r))
  | [],[]=>⟨some ∅,0⟩
  | c::cs,z::zs=>
    let tail:=flux cs zs
    ⟨tail.value.map (fun s=>rowParity c z ∆ s),tail.calls+4⟩
  | _,_=>⟨none,0⟩

theorem flux_marked (cs : List (Contact r)) (ks : List Choice) :
    (flux cs (ks.map mark)).value=reading (cs.map Contact.sensor) ks := by
  induction cs generalizing ks with
  | nil=>cases ks <;> rfl
  | cons c cs ih=>cases ks <;> simp [flux,reading,ih]

def Common (P : Public) (zs : List Row) :=
  (localRead zs).value.isSome=true ∧ (flux P.switches zs).value=some P.target

theorem lift (P : Public) (zs : List Row) (yes : Common P zs) :
    ∃ks,(localRead zs).value=some ks ∧ reading P.board ks=some P.target := by
  obtain ⟨ks,ok⟩:=Option.isSome_iff_exists.mp yes.1
  exact ⟨ks,ok,by simpa only [(local_iff ..).mp ok,flux_marked,Public.board] using yes.2⟩

theorem compatible (P : Public) : (∃zs,Common P zs) ↔ P.target∈outputs P.board := by
  constructor
  · rintro ⟨zs,yes⟩
    obtain ⟨ks,_,hit⟩:=lift P zs yes
    exact (reachable ..).mpr ⟨ks,hit⟩
  · intro possible
    obtain ⟨ks,hit⟩:=(reachable ..).mp possible
    exact ⟨ks.map mark,Option.isSome_iff_exists.mpr ⟨ks,(local_iff ..).mpr rfl⟩,by simpa only [flux_marked] using hit⟩

theorem visits (cs : List (Contact r)) (zs : List Row) : (localRead zs).calls≤zs.length ∧
    (flux cs zs).calls=4*min cs.length zs.length := by
  constructor
  · induction zs with
    | nil=>rfl
    | cons z zs ih=>cases h : readRow z <;> simp [localRead,h]
                    omega
  · induction cs generalizing zs with
    | nil=>cases zs <;> simp [flux]
    | cons c cs ih=>cases zs <;> simp [flux,ih,Nat.succ_min_succ,Nat.mul_succ]

end PhysicalPnp.ClauseTwoTerminal.Pins
