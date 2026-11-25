import PhysicalPnp.RingTapeTriples
import PhysicalPnp.RingTapePackets
import PhysicalPnp.SingleRailSAT

/-! Routing reads equality of port names and their row-major occurrence order.
Changing every name by an injection therefore preserves both permutations and any
standalone byte encoding that reads those permutations. -/
namespace PhysicalPnp.RingTapeRelabel
open WiringTripleRouting SharingCircle

def castOcc (h : m=n) (s : Occ m) : Occ n := (s.1.cast h,s.2)

theorem next_congr [DecidableEq A] [DecidableEq B] (f : Occ m→A) (g : Occ m→B)
    (same : ∀s t,f s=f t ↔ g s=g t) : next f=next g := by
  apply Equiv.ext
  intro s
  have fib : fiber f (f s)=fiber g (g s) := by
    unfold fiber
    congr 1
    funext i
    by_cases h : f i=f s
    · simp [h,(same i s).mp h]
    · simp [h,mt (same i s).mpr h]
  change (fiber f (f s)).formPerm s=(fiber g (g s)).formPerm s
  rw [fib]

theorem mapped_name (ts : List (Triple A)) (f : A→B)
    (o : Occ (ts.map (WiringResidue.move f)).length) :
    name (ts.map (WiringResidue.move f)) o=f (name ts (castOcc (List.length_map ..) o)) := by
  simp only [name,List.get_eq_getElem,List.getElem_map,castOcc]
  unfold pick
  split <;> (try split) <;> rfl

/-- An observation may use the entire pair of ordered routing tables. Its state-space
size can grow with the number of rows. -/
def observe [DecidableEq V] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (ts : List (Triple V)) : Y := out ts.length (rail ts) (copy ts)

private def named [DecidableEq V] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (key : Occ m→V) := out m (endpoint (next key) 1) (endpoint (next key) 2)

private theorem obs [DecidableEq V] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (ts : List (Triple V)) : observe out ts=named out (name ts) := by
  rw [observe,rail,WiringTripleRouting.copy,compile_eq];rfl

private theorem across [DecidableEq A] [DecidableEq B] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    {m n : ℕ} (h : m=n) (f : Occ m→A) (g : Occ n→B)
    (tie : ∀s t,f s=f t ↔ g (castOcc h s)=g (castOcc h t)) : named out f=named out g := by
  subst n
  have e:=next_congr f g tie
  simp only [named,e]

theorem observe_map [DecidableEq A] [DecidableEq B] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (ts : List (Triple A)) (f : A→B) (inj : Function.Injective f) :
    observe out (ts.map (WiringResidue.move f))=observe out ts := by
  rw [obs,obs]
  apply across out (List.length_map ..)
  intro a b
  rw [mapped_name,mapped_name,inj.eq_iff]

theorem observe_dense [DecidableEq V] (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (ts : List (Triple V)) (cover : ∀v,v∈WiringSATTriples.directory ts) :
    observe out (WiringSATTriples.dense ts)=observe out ts :=
  observe_map out ts (WiringSATTriples.directory ts).idxOf
    (fun {a b} eq=>(List.idxOf_inj (cover a) (cover b)).mp eq)

theorem same_numbered (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y)
    (F : LocalReferenceSpin.Formula n) :
    observe out (RingTapeTriples.rows F)=observe out (WiringSATTriples.dense (WiringSATTriples.compile F)) :=
  (observe_map out (WiringSATTriples.compile F) (RingTapeTriples.key F)
    (RingTapeTriples.key_injective F)).trans
    (observe_dense out (WiringSATTriples.compile F) (WiringSATTriples.listed F)).symm

theorem same_board (out : (m : ℕ) → Order (30*m) → Order (30*m) → Y) (w : Word) :
    observe out (RingTapeTriples.rows (WiringSATTriples.source w).formula)=
      observe out (WiringSATTriples.board w) :=
  same_numbered out (WiringSATTriples.source w).formula

def itinerary (m : ℕ) (p q : Order (30*m)) :=
  RingTapePackets.itinerary (rot _) (WiringSingleRail.copies p q)

def file (m : ℕ) (p q : Order (30*m)) :=
  SharingCircle.word (rot _) (WiringSingleRail.copies p q)

theorem same_itinerary (w : Word) : observe itinerary (RingTapeTriples.rows (WiringSATTriples.source w).formula)=
    RingTapePackets.itinerary (rot _) (SingleRailSAT.program w) := same_board itinerary w

theorem same_file (w : Word) : observe file (RingTapeTriples.rows (WiringSATTriples.source w).formula)=
    SingleRailSAT.file w := (same_board file w).trans (SingleRailSAT.file_eq w).symm

theorem ring_file (w : Word) :
    let ts:=RingTapeTriples.rows (WiringSATTriples.source w).formula
    SharingCircle.word (rot _) (WiringSingleRail.copies (rail ts) (WiringTripleRouting.copy ts))=
      SingleRailSAT.file w := same_file w

/-- The unary triple writer sends three consecutive numeric fields per row. -/
theorem source_fields (F : LocalReferenceSpin.Formula n) :
    RingTapeTriples.bytes F=((RingTapeTriples.rows F).flatMap Triple.sites).flatMap RingTapeSource.unary := by
  simp only [RingTapeTriples.bytes,List.flatMap_assoc]
  apply List.flatMap_congr
  intro t _
  simp [RingTapeTriples.rowBytes,Triple.sites,List.append_assoc]

end PhysicalPnp.RingTapeRelabel
