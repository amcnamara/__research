import PhysicalPnp.ClauseTwoTerminalCNF

/-! Each active setting is specified by two numbered endpoints. An orientation
is recorded for experiments with signed mean currents. The parity reader only
needs the two endpoints. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Cell Choice)
open LocalReferenceSpin (Formula allOccurrences)
open scoped symmDiff

structure Arc (r : ℕ) where
  src : Fin r
  dst : Fin r
deriving DecidableEq, Repr

structure Contact (r : ℕ) where
  left : Arc r
  right : Arc r
deriving DecidableEq, Repr

def Contact.sensor (C : Contact r) : Cell r := ⟨edge C.left.src C.left.dst,edge C.right.src C.right.dst⟩

def stageArc (q : ℕ) (i : Fin s) : Arc (s+1+q) := ⟨port q i.castSucc,port q i.succ⟩

def rootArc (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) (b : Bool) : Arc (Size v c q) :=
  ⟨port q (variableStage c i).castSucc,tip W ids i b⟩

def rootContact (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) : Contact (Size v c q) :=
  ⟨rootArc W ids i true,rootArc W ids i false⟩

def occurrenceContact (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) : Contact (Size v c q) :=
  ⟨⟨joint (v+c) k,tip W ks (W k).variableId (W k).blocked⟩,stageArc q (clauseStage v (W k).clauseId)⟩

def laterContacts (W : Wiring v c q) : List (Fin q) → List (Contact (Size v c q))
  | [] => []
  | k::ks => occurrenceContact W k ks :: laterContacts W ks

def contacts (W : Wiring v c q) (ids : List (Fin q)) :=
  (List.finRange v).map (rootContact W ids) ++ laterContacts W ids

@[simp] theorem root_sensor (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) :
    (rootContact W ids i).sensor=rootCell W ids i := rfl

@[simp] theorem extra_sensor (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) :
    (occurrenceContact W k ks).sensor=occurrenceCell W k ks := by
  unfold Contact.sensor occurrenceContact occurrenceCell splitEdge edge
  rw [symmDiff_comm ({joint (v+c) k} : Signal (Size v c q))]
  rfl

theorem sensors (W : Wiring v c q) (ids : List (Fin q)) : (contacts W ids).map Contact.sensor=cells W ids := by
  have extra (ks : List (Fin q)) : (laterContacts W ks).map Contact.sensor=occurrences W ks := by
    induction ks <;> simp_all [occurrences,laterContacts]
  simp [contacts,cells,List.map_map,Function.comp_def,extra]

structure Public where
  width : ℕ
  source : Fin width
  sink : Fin width
  switches : List (Contact width)
deriving DecidableEq, Repr

def Public.target (P : Public) : Signal P.width := edge P.source P.sink
def Public.board (P : Public) := P.switches.map Contact.sensor

def publish (F : Formula n) : Public :=
  let s := n+1+F.length
  let q := (allOccurrences F).length
  ⟨s+1+q,port q (0 : Fin (s+1)),port q (Fin.last s),contacts (wiring F) (order F)⟩

theorem published_target (F : Formula n) : (publish F).target=demand F := by
  unfold demand code
  rw [boundary_all]
  simp [publish,Public.target,edge,map_add,port]

theorem published_board (F : Formula n) : (publish F).board=panel F := sensors ..

theorem published_iff (F : Formula n) : (publish F).target∈ClauseSyndrome.outputs (publish F).board ↔
    ∃x,F.eval x=true := by rw [published_target,published_board,panel_iff]

end PhysicalPnp.ClauseTwoTerminal
