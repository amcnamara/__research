import PhysicalPnp.TourSwitchAffineUnitsSearch
import PhysicalPnp.TourSwitchAffineUnitsCoordinates

/-! In an all-affine ring, a generating relative offset forces any
injective local choice to be uniform. The returned flags therefore decide
the tour question on the actual union of edges for any presented numbering. -/
namespace PhysicalPnp.TourSwitchAffineUnits

open TourSwitchTranslation (Lane Vertex)
open TourSwitchLayers (lift runList)

def edge (cs : Fin (b+1)→Layer s) (u v : Vertex b s) := decide
  (v.1=finRotate (b+1) u.1 ∧
    (v.2=((cs u.1).motion false).apply u.2 ∨ v.2=((cs u.1).motion true).apply u.2))

def Tour (cs : Fin (b+1)→Layer s) : Prop := ∃q : Equiv.Perm (Vertex b s),
    (∀ u,edge cs u (q u)=true) ∧ q.IsCycleOn Set.univ

noncomputable def path (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale) (fs : Fin (b+1)→Bool) :=
  lift (fun i => alternatives (cs i) (units i) (fs i))

theorem path_edges (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale) (fs : Fin (b+1)→Bool) :
    ∀u,edge cs u (path cs units fs u)=true := by
  rintro ⟨i,x⟩
  apply decide_eq_true
  refine ⟨rfl,?_⟩
  change ((cs i).motion (fs i)).apply x=_ ∨ ((cs i).motion (fs i)).apply x=_
  cases fs i <;> simp

theorem extract (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale)
    (connected : ∀i, Linked (cs i)) (q : Equiv.Perm (Vertex b s))
    (cover : ∀u,edge cs u (q u)=true) : ∃fs,q=path cs units fs := by
  have row (i) (x : Lane s) := of_decide_eq_true (cover (i,x))
  have use (i : Fin (b+1)) : ∃ f : Bool, ∀x : Lane s,(q (i,x)).2=alternatives (cs i) (units i) f x := by
    apply TourSwitchExceptionalGraph.uniform_pair _ (linked_pair _ _ (connected i))
    · intro x y h
      exact congrArg Prod.snd (q.injective (Prod.ext ((row i x).1.trans (row i y).1.symm) h))
    · exact fun x=>(row i x).2
  choose f hf using use
  exact ⟨f,Equiv.ext (fun ⟨i,x⟩=>Prod.ext (row i x).1 (hf i x))⟩

def trace : {n : ℕ} → (Fin n→Layer s) → (Fin n→Bool) → Motion s
  | 0,_,_ => one s
  | _+1,cs,fs => followed ((cs 0).motion (fs 0)) (trace (fun i=>cs i.succ) (fun i=>fs i.succ))

theorem trace_chosen (cs : Fin n→Layer s) (fs : Fin n→Bool) : Chosen (List.ofFn cs) (List.ofFn fs) (trace cs fs) := by
  induction n with
  | zero => simp only [List.ofFn_zero,trace]; exact .nil
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ]; exact .cons (fs 0) (ih _ _)

theorem trace_unit (cs : Fin n→Layer s) (units : ∀i,IsUnit (cs i).scale) (fs : Fin n→Bool) : IsUnit (trace cs fs).scale := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => exact (ih (fun i=>cs i.succ) (fun i=>units i.succ) (fun i=>fs i.succ)).mul (units 0)

theorem trace_perm (cs : Fin n→Layer s) (units : ∀i,IsUnit (cs i).scale) (fs : Fin n→Bool) :
    (trace cs fs).perm (trace_unit cs units fs) = runList (List.ofFn fun i=>alternatives (cs i) (units i) (fs i)) := by
  induction n with
  | zero => rw [List.ofFn_zero,runList]; apply Equiv.ext; intro x; change 1*x+0=x; simp
  | succ n ih =>
    rw [List.ofFn_succ,runList,←ih (fun i=>cs i.succ) (fun i=>units i.succ) (fun i=>fs i.succ)]
    apply Equiv.ext
    intro x
    exact followed_apply ((cs 0).motion (fs 0)) (trace (fun i : Fin n=>cs i.succ) (fun i=>fs i.succ)) x

theorem path_tour (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale) (fs : Fin (b+1)→Bool) :
    (path cs units fs).IsCycleOn Set.univ ↔ ((trace cs fs).perm (trace_unit cs units fs)).IsCycleOn Set.univ := by
  rw [path,TourSwitchLayers.tour_iff,TourSwitchLayers.lap_list,trace_perm]

private theorem list_units (cs : Fin n→Layer s) (units : ∀i,IsUnit (cs i).scale) :
    ∀c∈List.ofFn cs, IsUnit c.scale := by
  intro c mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact units i

private theorem flags_tour (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale)
    (fs : List Bool) (t : Motion s) (unit : IsUnit t.scale) (h : Chosen (List.ofFn cs) fs t)
    (tour : (t.perm unit).IsCycleOn Set.univ) :
    (path cs units (TourSwitchTranslation.flags fs)).IsCycleOn Set.univ := by
  have len := (normalize h).2.length_eq
  rw [length,List.length_ofFn] at len
  have other := trace_chosen cs (TourSwitchTranslation.flags fs)
  rw [TourSwitchTranslation.flags_list fs len] at other
  obtain rfl := other.unique h
  exact (path_tour cs units _).2 tour

theorem graph_sound (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale)
    (fs : List Bool) (hit : plain (List.ofFn cs)=some fs) :
    (∀u,edge cs u (path cs units (TourSwitchTranslation.flags fs) u)=true) ∧
      (path cs units (TourSwitchTranslation.flags fs)).IsCycleOn Set.univ := by
  obtain ⟨w,found,eq⟩ := Option.map_eq_some_iff.mp hit
  have ids : ∀f : Bool,TourSwitchMerge.Stores (TourSwitchMerge.initial (1 : Equiv.Perm (Lane s))) (1 : Equiv.Perm (Lane s)) :=
    fun _=>TourSwitchMerge.initial_stores _
  obtain ⟨t,unit,h,tour⟩ := sound _ _ ids _ (list_units cs units) w found
  subst fs
  exact ⟨path_edges cs units _,flags_tour cs units _ t unit h (by simpa using tour)⟩

theorem graph_iff (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale) (linked : ∀i,Linked (cs i)) :
    (plain (List.ofFn cs)).isSome=true ↔ Tour cs := by
  constructor
  · intro yes
    obtain ⟨fs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,graph_sound cs units fs hit⟩
  · rintro ⟨q,legal,tour⟩
    obtain ⟨fs,rfl⟩ := extract cs units linked q legal
    apply (plain_iff _ (list_units cs units)).2
    exact ⟨_,_,_,trace_chosen cs fs,(path_tour cs units fs).1 tour⟩

theorem chart_iff (cs : Fin (b+1)→Layer s) (units : ∀i,IsUnit (cs i).scale) (linked : ∀i,Linked (cs i))
    (A : TourSwitchParse.Matrix n) (e : Vertex b s ≃ Fin n) (rep : ∀u v,A (e u) (e v)=edge cs u v) :
    (plain (List.ofFn cs)).isSome=true ↔ TourSwitchRawBranch.Hamiltonian A := by
  rw [graph_iff cs units linked]
  have transport (q : Equiv.Perm (Vertex b s)) : TourSwitchParse.Cover A (e.permCongr q) ↔ ∀u,edge cs u (q u)=true := by
    constructor
    · intro h u; simpa [Equiv.permCongr_apply,rep] using h (e u)
    · intro h v
      obtain ⟨u,rfl⟩ := e.surjective v
      simpa [Equiv.permCongr_apply,rep] using h u
  constructor
  · rintro ⟨q,h,t⟩
    exact ⟨_,(transport q).2 h,(TourSwitchPresentation.conjugate_tour e q).2 t⟩
  · rintro ⟨q,h,t⟩
    obtain ⟨p,rfl⟩ := e.permCongr.surjective q
    exact ⟨p,(transport p).1 h,(TourSwitchPresentation.conjugate_tour e p).1 t⟩

end PhysicalPnp.TourSwitchAffineUnits
