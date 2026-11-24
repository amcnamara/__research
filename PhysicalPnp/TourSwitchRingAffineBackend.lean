import PhysicalPnp.TourSwitchRingAffineFit
import PhysicalPnp.TourSwitchAffineUnitsGraph

/-! Run the existing affine orbit solver on two public dense tables per
layer. The first pair is unrestricted. Every other pair is read through
the coefficient checker. Returned flags specify a single cyclic cover. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane flags)
open TourSwitchAffineUnits (Layer alternatives trace trace_perm trace_unit trace_chosen)
open TourSwitchTranslationExceptional (Witness)
open TourSwitchLayers (lift)

abbrev Bank (b s : ℕ) := Fin (b+1) → PairTables s
abbrev Actions (b s : ℕ) := Fin (b+1) → Bool → Equiv.Perm (Lane s)

def fitAll (t : Bank b s) : Option (Vector (Layer s) b) :=
  let tests := Vector.ofFn fun i : Fin b => fit (t i.succ)
  if (List.finRange b).all (fun i => (tests.get i).isSome) then
    some (tests.map (fun x => x.getD ⟨0,0,0⟩)) else none

theorem fitAll_good {t : Bank b s} {cs : Vector (Layer s) b} (found : fitAll t=some cs) (i : Fin b) :
    IsUnit (cs.get i).scale ∧ Fits (t i.succ) (cs.get i) := by
  unfold fitAll at found
  dsimp only at found
  split at found
  next all_ =>
    cases found
    have exists_ : (fit (t i.succ)).isSome := by
      simpa [Vector.get] using List.all_eq_true.mp all_ i (List.mem_finRange i)
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp exists_
    simpa [Vector.get,ha] using (fit_iff _ _).mp ha
  next => contradiction

theorem fitAll_found (t : Bank b s) (ok : ∀ i : Fin b,(fit (t i.succ)).isSome=true) :
    (fitAll t).isSome=true := by simp [fitAll,List.all_eq_true,Vector.get,ok]

def backend (t : Bank b s) : Option Witness :=
  (fitAll t).bind fun cs => TourSwitchAffineUnits.solve (t 0) (List.ofFn cs.get)

def coverPath (p : Actions b s) (f : Fin (b+1) → Bool) := lift (fun i => p i (f i))

def useFlags (w : Witness) : Fin (b+1) → Bool := Fin.cons w.1 (flags w.2)

private theorem lap_iff (p : Actions b s) (cs : Fin b → Layer s) (units : ∀i,IsUnit (cs i).scale)
    (tail : ∀ (i : Fin b) f a,p i.succ f a=((cs i).motion f).apply a)
    (f : Fin (b+1) → Bool) : (coverPath p f).IsCycleOn Set.univ ↔
    ((trace cs (fun i => f i.succ)).perm (trace_unit cs units _) * p 0 (f 0)).IsCycleOn Set.univ := by
  rw [coverPath,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list,List.ofFn_succ,TourSwitchLayers.runList,trace_perm]
  have eq : (fun i : Fin b => p i.succ (f i.succ))=(fun i => alternatives (cs i) (units i) (f i.succ)) :=
    funext (fun i => Equiv.ext (tail i _))
  rw [eq]

private theorem units_on_list (cs : Fin b → Layer s) (u : ∀ i, IsUnit (cs i).scale) :
    ∀ c ∈ List.ofFn cs, IsUnit c.scale := by
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact u i

theorem backend_sound (t : Bank b s) (p : Actions b s) (stored : ∀i f,TourSwitchMerge.Stores (t i f) (p i f))
    (w : Witness) (hit : backend t=some w) : (coverPath p (useFlags w)).IsCycleOn Set.univ := by
  obtain ⟨cs,found,yes⟩ := Option.bind_eq_some.mp hit
  have unit (i) := (fitAll_good found i).1
  have agrees (i : Fin b) f a := (stored i.succ f a).symm.trans ((fitAll_good found i).2 f a)
  obtain ⟨mt,uf,chosen,cycle⟩ := TourSwitchAffineUnits.sound (t 0) (p 0) (stored 0)
    (List.ofFn cs.get) (units_on_list cs.get unit) w yes
  have len : w.2.length=b := by
    simpa using (TourSwitchAffineUnits.normalize chosen).2.length_eq
  have actual := trace_chosen cs.get (flags w.2 : Fin b→Bool)
  rw [TourSwitchTranslation.flags_list w.2 len] at actual
  obtain rfl := actual.unique chosen
  apply (lap_iff p cs.get unit agrees (useFlags w)).2
  simpa [useFlags] using cycle

theorem backend_complete (t : Bank b s) (p : Actions b s) (stored : ∀i f,TourSwitchMerge.Stores (t i f) (p i f))
    (fits : ∀ i : Fin b,(fit (t i.succ)).isSome=true) :
    (backend t).isSome=true ↔ ∃ f,(coverPath p f).IsCycleOn Set.univ := by
  constructor
  · rintro h
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,backend_sound t p stored w hit⟩
  · rintro ⟨f,cycle⟩
    obtain ⟨cs,found⟩ := Option.isSome_iff_exists.mp (fitAll_found t fits)
    have unit (i) := (fitAll_good found i).1
    have agrees (i : Fin b) g a := (stored i.succ g a).symm.trans ((fitAll_good found i).2 g a)
    unfold backend
    rw [found]
    change (TourSwitchAffineUnits.solve (t 0) (List.ofFn cs.get)).isSome=true
    apply (TourSwitchAffineUnits.complete _ (p 0) (stored 0) _ (units_on_list cs.get unit)).2
    exact ⟨(f 0,List.ofFn (fun i => f i.succ)),_,trace_unit cs.get unit _,trace_chosen cs.get _,
      (lap_iff p cs.get unit agrees f).mp cycle⟩

end PhysicalPnp.TourSwitchRingDiscovery
