import PhysicalPnp.TourSwitchClauseRaw
import PhysicalPnp.TourSwitchFlagSync

/-! Lay out the clause router in time. Two public layers carry the port link
and an identity. Each other layer carries the two alternatives of one variable.
Connecting all flags in a variable layer to one anchor enforces precisely the
SAT witness shared across its occurrences. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat
open TourSwitchFlagSplice (Stable relative choose FlagTour OrdinaryTour)
open TourSwitchFlagSync (Agrees)

abbrev Vertex (n s b : ℕ) := Fin (n+2) × Site s b

def gates (s : ℕ) (F : CNF (Fin n)) (a : Fin n → Bool) : Fin (n+2) → Perm (Site s F.length) :=
  Fin.cons (rotate (port F.length s) * bridge s F.length)
    (Fin.cons 1 (fun i => rotate (pulse s F i (a i))))

def layers (s : ℕ) (F : CNF (Fin n)) (a : Fin n → Bool) := TourSwitchLayers.lift (gates s F a)
def lower (s : ℕ) (F : CNF (Fin n)) := layers s F (fun _ => false)
def upper (s : ℕ) (F : CNF (Fin n)) := layers s F (fun _ => true)

theorem layers_iff (s : ℕ) (F : CNF (Fin n)) (a : Fin n → Bool) :
    (layers s F a).IsCycleOn Set.univ ↔ (program s F a).IsCycleOn Set.univ := by
  rw [layers,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list]
  simp [gates,List.ofFn_succ,TourSwitchLayers.runList,program]

def anchor (s b : ℕ) : Site s b := (0,0)
def layerBit (a : Fin n → Bool) : Fin (n+2) → Bool := Fin.cons false (Fin.cons false a)
def setting (a : Fin n → Bool) (v : Vertex n s b) : Bool := layerBit a v.1

def Shared (f : Vertex n s b → Bool) : Prop :=
  ∀ (i : Fin n) (z : Site s b), f (i.succ.succ,anchor s b) = f (i.succ.succ,z)

def flags (f : Vertex n s b → Bool) (i : Fin n) := f (i.succ.succ,anchor s b)

theorem setting_shared (a : Fin n → Bool) : Shared (setting (s:=s) (b:=b) a) := fun _ _ => rfl

theorem setting_stable (s : ℕ) (F : CNF (Fin n)) (a : Fin n → Bool) :
    Stable (relative (lower s F) (upper s F)) (setting a) := by
  rintro ⟨i,z⟩
  change layerBit a ((finRotate (n+2)).symm (finRotate (n+2) i))=layerBit a i
  rw [Equiv.symm_apply_apply]

theorem choose_layers (s : ℕ) (F : CNF (Fin n)) (f : Vertex n s F.length → Bool)
    (st : Stable (relative (lower s F) (upper s F)) f) (coherent : Shared f) :
    choose (lower s F) (upper s F) f st=layers s F (flags f) := by
  apply Equiv.ext
  rintro ⟨i,z⟩
  rw [TourSwitchFlagSplice.choose_apply]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · cases h : f (0,z) <;> simp [h,lower,upper,layers,TourSwitchLayers.lift,gates]
  · cases h : f (Fin.succ 0,z) <;> simp [h,lower,upper,layers,TourSwitchLayers.lift,gates]
  · rw [←coherent k z]
    cases h : f (k.succ.succ,anchor s F.length) <;>
      simp [h,lower,upper,layers,TourSwitchLayers.lift,gates,flags]

theorem shared_iff (F : CNF (Fin n)) :
    FlagTour (lower (slots F) F) (upper (slots F) F) Shared ↔ ∃a,F.eval a=true := by
  constructor
  · rintro ⟨f,st,coherent,tour⟩
    rw [choose_layers _ _ _ st coherent,layers_iff,full_cycle_iff] at tour
    exact ⟨_,tour⟩
  · rintro ⟨a,ok⟩
    refine ⟨setting a,setting_stable _ F a,setting_shared a,?_⟩
    rw [choose_layers _ _ _ _ (setting_shared a),layers_iff,full_cycle_iff]
    simpa [flags,setting,layerBit] using ok

def address (n s b : ℕ) : Vertex n s b ≃ Fin ((n+2)*states s b) :=
  ((Equiv.refl _).prodCongr (number s b)).trans finProdFinEquiv

def ties (n s b : ℕ) : List (TourSwitchFlagSync.Tie ((n+2)*states s b)) :=
  (List.finRange n).flatMap fun i => (List.finRange (states s b)).map fun z =>
    (address n s b (i.succ.succ,anchor s b), address n s b (i.succ.succ,(number s b).symm z))

theorem ties_length (n s b : ℕ) : (ties n s b).length=n*states s b := by
  simp [ties,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem ties_iff (f : Fin ((n+2)*states s b) → Bool) :
    Agrees (ties n s b) f ↔ Shared (f ∘ address n s b) := by
  constructor
  · intro eq i z
    have hit := eq _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨number s b z,List.mem_finRange _,rfl⟩⟩)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hit
  · intro eq t ht
    obtain ⟨i,_,hz⟩:=List.mem_flatMap.mp ht
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
    exact eq i ((number s b).symm j)

def wired (s : ℕ) (F : CNF (Fin n)) :=
  let e:=address n s F.length
  TourSwitchFlagSync.compile (e.permCongr (lower s F)) (e.permCongr (upper s F)) (ties n s F.length)

theorem wired_iff (F : CNF (Fin n)) :
    OrdinaryTour (wired (slots F) F).off (wired (slots F) F).on ↔ ∃a,F.eval a=true := by
  unfold wired
  rw [TourSwitchFlagSync.compile_iff]
  rw [show Agrees (ties n (slots F) F.length) =
    (fun f=>Shared (f ∘ address n (slots F) F.length)) from funext fun f=>propext (ties_iff f)]
  rw [TourSwitchFlagSync.relabel_iff,shared_iff]

theorem wired_size (s : ℕ) (F : CNF (Fin n)) :
    (wired s F).size≤(2*n+2)*states s F.length := by
  apply (TourSwitchFlagSync.compile_size ..).trans
  rw [ties_length]
  exact le_of_eq (by ring)

end PhysicalPnp.TourSwitchClauseRouter
