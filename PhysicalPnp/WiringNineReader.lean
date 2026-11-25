import PhysicalPnp.WiringNinePhasePort
import PhysicalPnp.WiringCrossingDefectReaderFile

/-! Compile a public nine-position phase from the original binary word.
Station order supplies the lane number. The data and copy names are read
from the clauses and need not encode the lane numerically. -/
namespace PhysicalPnp.WiringNineReader
open Std.Sat
open SharingCircle (Triple Site Order data copy)
open WiringNinePhase (selected weight)
open WiringCrossingDefect (Lane lane)
open WiringCrossingDefect.Reader (Station mounted parse station formula_eq)

def coupled [DecidableEq V] (v : V) (s : Station V) : Bool :=
  decide (s.copyRow.a=v ∧ s.copyRow.b=s.dataRow.b ∧ s.copyRow.c=s.dataRow.c)

/-- Replace a copy name by a data name only when their two other legs agree. -/
def head [DecidableEq V] (ss : List (Station V)) (v : V) : V :=
  ((ss.find? (coupled v)).map (fun s=>s.dataRow.a)).getD v

def windows [DecidableEq V] (ss : List (Station V)) : List (Triple V) :=
  ss.map (fun s=>⟨s.window.a,s.window.b,head ss s.window.c⟩)

def choices (s : Station V) (i : ℕ) :=
  if selected (i : Lane) then [s.dataRow.a,s.copyRow.a] else [s.dataRow.b]

def names (ss : List (Station V)) : List V :=
  ss.zipIdx.flatMap (fun (s,i)=>choices s i)

def sumAt (x : V→ZMod 9) (t : Triple V) := x t.a+x t.b+x t.c

def phase (ts : List (Triple V)) (x : V→ZMod 9) : ZMod 9 :=
  (ts.zipIdx.map (fun (t,i)=>weight (i : Lane)*(1-sumAt x t))).sum

def prepare [DecidableEq V] (ss : List (Station V)) : ZMod 9 :=
  let selectedNames := names ss
  phase (windows ss) (fun v=>(selectedNames.contains v).toNat)

def port_code (w : Word) : Option (ZMod 9) := do
  let F ← HistoryCNF.parse w
  let ss ← parse F
  return prepare ss

theorem zip_tab (s : Fin n→α) : (List.ofFn s).zipIdx=List.ofFn fun i=>(s i,i.val) := by
  apply List.ext_getElem <;> simp [List.getElem_zipIdx]

theorem name_on [DecidableEq V] (e σ : Order (m*6)) (f : Site (m*6) ↪ V) (u : Site (m*6)) :
    (names (List.ofFn (station e σ f))).contains (f u) = SharingCircle.lift (selected ∘ lane) u := by
  rw [Bool.eq_iff_iff]
  simp only [names,zip_tab,List.contains_iff_mem,List.mem_flatMap,List.mem_ofFn,exists_exists_eq_and]
  have lane_eq (i : Fin (m*6)) : (i.val : Lane)=lane i := rfl
  simp only [choices,lane_eq]
  rcases u with ⟨j,l⟩
  have same (i k : Fin (m*6)) (a b : Fin 4) : f (i,a)=f (k,b) ↔ i=k ∧ a=b := by
    rw [f.injective.eq_iff,Prod.ext_iff]
  fin_cases l <;> simp only [station,SharingCircle.lift,SharingCircle.data,SharingCircle.copy,
    SharingCircle.left,SharingCircle.right,Function.comp_apply]
  all_goals
    constructor
    · rintro ⟨i,hi⟩;split at hi <;> simp_all [same]
    · intro yes;refine ⟨j,?_⟩;split <;> simp_all [same]

theorem head_on [DecidableEq V] (e σ : Order n) (f : Site n ↪ V) (i : Fin n) :
    head (List.ofFn (station e σ f)) (f (copy i))=f (data i) := by
  let ss := List.ofFn (station e σ f)
  let key := f (copy i)
  change ((ss.find? (coupled key)).map _).getD key=_
  cases h : ss.find? (coupled key) with
  | none =>
    have miss := List.find?_eq_none.mp h (station e σ f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simp [key,coupled,station] at miss
  | some s =>
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some h)
    have ok := List.find?_some h
    have same : k=i := by simpa [coupled,key,station,SharingCircle.copy] using ok
    cases same;rfl

theorem windows_tab [DecidableEq V] (e σ : Order n) (f : Site n ↪ V) :
    windows (List.ofFn (station e σ f))=List.ofFn (fun i=>
      (⟨f (data i),f (data (e i)),f (data (σ i))⟩ : Triple V)) := by
  rw [windows,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg (SharingCircle.Triple.mk _ _) (head_on e σ f (σ i))

theorem phase_tab (s : Fin n→Triple V) (x : V→ZMod 9) :
    phase (List.ofFn s) x=∑i : Fin n,weight (i.val : Lane)*(1-sumAt x (s i)) := by
  rw [phase,zip_tab,List.map_ofFn,List.sum_ofFn];rfl

theorem prepare_eq [DecidableEq V] (p : Order (m*6)) (f : Site (m*6) ↪ V) :
    prepare (List.ofFn (station (SharingCircle.rot _) p f))=
      WiringNinePhase.mismatch p (fun i=>((selected (lane i)).toNat : ZMod 9)) := by
  simp only [prepare,windows_tab,phase_tab,sumAt,name_on]
  rfl

theorem port_named (p : Order (m*6)) (f : Site (m*6) ↪ ℕ) (w : Word)
    (parsed : HistoryCNF.parse w=some ((SharingCircle.formula (SharingCircle.rot _) p).relabel f)) :
    port_code w=some (WiringNinePhase.mismatch p (fun i=>((selected (lane i)).toNat : ZMod 9))) := by
  simp [port_code,parsed,formula_eq,prepare_eq]

def canonical (n : ℕ) : Site n ↪ ℕ :=
  finProdFinEquiv.toEmbedding.trans (Fin.valEmbedding : Fin (n*4) ↪ ℕ)

theorem parsed_file (j : ℕ) (b : Bool) : HistoryCNF.parse (WiringNinePhase.file j b)=some
    ((SharingCircle.formula (SharingCircle.rot _) (WiringNinePhase.program j b)).relabel (canonical _)) := by
  simp only [WiringNinePhase.file,SharingCircle.word,HistoryCNF.parse_serialize,SharingCircle.coded,CNF.relabel_relabel]
  rfl

theorem port_file (j : ℕ) (b : Bool) : port_code (WiringNinePhase.file j b)=some (if b then 0 else 3) := by
  exact (port_named _ _ _ (parsed_file j b)).trans (congrArg some (WiringNinePhase.response j b))

end PhysicalPnp.WiringNineReader
