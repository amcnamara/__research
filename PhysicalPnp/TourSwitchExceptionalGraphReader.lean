import PhysicalPnp.TourSwitchExceptionalGraph
import PhysicalPnp.TourSwitchTranslationExceptional

/-! Turn a witness from the residue solver into a dense successor table on
the original numbered vertices. The solver needs the two exceptional tables
and the signed affine suffix. Correctness on a public matrix uses a supplied
chart agreeing with every entry of that matrix. -/
namespace PhysicalPnp.TourSwitchExceptionalGraph

open Equiv Equiv.Perm
open TourSwitchTranslation (Layer Lane Vertex flags linked)
open TourSwitchTranslationExceptional (Witness solve)
open TourSwitchMerge (Table Stores)

theorem graph_sound (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (w : Witness) (hit : solve ts (List.ofFn cs) = some w) :
    Cover p cs (path p cs w.1 (flags w.2)) ∧ (path p cs w.1 (flags w.2)).IsCycleOn Set.univ := by
  obtain ⟨t,chosen,tour⟩ := TourSwitchTranslationExceptional.sound ts p stored _ w hit
  have len : w.2.length = b := by simpa using chosen.length_eq
  have actual := TourSwitchTranslation.trace_chosen cs (flags w.2)
  rw [TourSwitchTranslation.flags_list w.2 len] at actual
  refine ⟨path_cover p cs w.1 (flags w.2),(path_tour p cs w.1 (flags w.2)).2 ?_⟩
  rwa [actual.unique chosen]

theorem graph_iff (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (first : LinkedPair p) (good : ∀ i, linked (cs i) = true) :
    (solve ts (List.ofFn cs)).isSome = true ↔ Tour p cs := by
  constructor
  · intro yes
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,graph_sound ts p stored cs w hit⟩
  · rintro ⟨q,legal,tour⟩
    obtain ⟨f,fs,rfl⟩ := extract p cs first good q legal
    exact (TourSwitchTranslationExceptional.complete ts p stored _).2
      ⟨f,_,_,TourSwitchTranslation.trace_chosen cs fs,(path_tour ..).1 tour⟩

/-- Index both the returned flags and the chosen suffix motions once, then
write one destination for every numbered vertex. Only the concrete public
tables, the chart and the returned flags enter this computation. -/
def successor (e : Vertex b s ≃ Fin n) (ts : Bool → Table (s+1)) (cs : Fin b → Layer s)
    (w : Witness) : Table n :=
  let bits := w.2.toArray
  let first := ts w.1
  let motions := Vector.ofFn (fun i : Fin b => (cs i).motion (bits[i.val]?.getD false))
  Vector.ofFn fun i =>
    let u := e.symm i
    let lane := Fin.cases (first.get u.2) (fun j => (motions.get j).perm u.2) u.1
    e (finRotate (b+1) u.1,lane)

theorem successor_stores (e : Vertex b s ≃ Fin n) (ts : Bool → Table (s+1))
    (p : Pair s) (stored : ∀ f, Stores (ts f) (p f)) (cs : Fin b → Layer s) (w : Witness) :
    Stores (successor e ts cs w) (e.permCongr (path p cs w.1 (flags w.2))) := by
  intro i
  obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective i
  have at_ (f : Bool) (a : Lane s) : (ts f).get a = p f a := stored f a
  induction j using Fin.cases with
  | zero =>
    simpa [successor,path,TourSwitchLayers.lift,transitions,Equiv.permCongr_apply,Vector.get]
      using congrArg (fun v : Lane s => e (finRotate (b+1) 0,v)) (at_ w.1 a)
  | succ j => simp [successor,path,TourSwitchLayers.lift,transitions,Equiv.permCongr_apply,Vector.get,flags]

/-- Every successful call yields a full witness for the supplied numbered
graph. Linkedness is needed only to rule out additional covers on failure. -/
theorem numbered_sound {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (rep : Presents A e p cs) (w : Witness)
    (hit : solve ts (List.ofFn cs) = some w) :
    ∃ q : Perm (Fin n), Stores (successor e ts cs w) q ∧
      TourSwitchParse.Cover A q ∧ q.IsCycleOn Set.univ := by
  obtain ⟨legal,tour⟩ := graph_sound ts p stored cs w hit
  exact ⟨_,successor_stores e ts p stored cs w,(transfer rep _).2 legal,
    (TourSwitchPresentation.conjugate_tour e _).2 tour⟩

theorem numbered_iff {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (rep : Presents A e p cs) (first : LinkedPair p)
    (good : ∀ i, linked (cs i) = true) :
    (solve ts (List.ofFn cs)).isSome = true ↔ TourSwitchRawBranch.Hamiltonian A :=
  (graph_iff ts p stored cs first good).trans (chart_iff rep).symm

/-- Run the supplied-chart search and emit an actual list of destination
numbers in the format read by the independent raw graph verifier. -/
def run (e : Vertex b s ≃ Fin n) (ts : Bool → Table (s+1)) (cs : Fin b → Layer s) :
    Option (List ℕ) := (solve ts (List.ofFn cs)).map fun w =>
  TourSwitchRawBranch.destinations (successor e ts cs w)

theorem run_iff {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (rep : Presents A e p cs) (first : LinkedPair p)
    (good : ∀ i, linked (cs i) = true) :
    (run e ts cs).isSome = true ↔ TourSwitchRawBranch.Hamiltonian A := by
  simpa [run] using numbered_iff ts p stored cs rep first good

theorem run_witness {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (rep : Presents A e p cs) (out : List ℕ) (hit : run e ts cs = some out) :
    ∃ q : Perm (Fin n), out = List.ofFn (fun i => (q i).val) ∧
      TourSwitchParse.Cover A q ∧ q.IsCycleOn Set.univ := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨q,eq,legal,tour⟩ := numbered_sound ts p stored cs rep w h
  exact ⟨q,congrArg List.ofFn (funext fun i => congrArg Fin.val (eq i)),legal,tour⟩

theorem verify_output {A : TourSwitchParse.Matrix n} {e : Vertex b s ≃ Fin n}
    (ts : Bool → Table (s+1)) (p : Pair s) (stored : ∀ f, Stores (ts f) (p f))
    (cs : Fin b → Layer s) (rep : Presents A e p cs) (regular : TourSwitchParse.Regular A)
    (out : List ℕ) (hit : run e ts cs = some out) :
    TourSwitchRawBranch.verify (TourSwitchWord.encode A) out = true := by
  rw [TourSwitchRawBranch.verify_iff,TourSwitchWord.encode_length,TourSwitchWord.side_square,
    TourSwitchWord.matrix_encode]
  exact ⟨rfl,regular,run_witness ts p stored cs rep out hit⟩

end PhysicalPnp.TourSwitchExceptionalGraph
