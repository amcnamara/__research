import PhysicalPnp.TourSwitchRegularization
import PhysicalPnp.TourSwitchPresentation

/-! Enumerate forced arcs in a public Boolean adjacency matrix and delete
one matched row/column. Numbering is dense after every contraction, and
each new row and column has at most as many neighbors as its old source. -/
namespace PhysicalPnp.TourSwitchRegularization

open Equiv Equiv.Perm
open TourSwitchParse (neighbors Regular)
variable {V W : Type*}

def neighborsCount [Fintype V] (h : V → Bool) : ℕ := (Finset.univ.filter (fun i => h i=true)).card

def Bounded [Fintype V] (A : Graph V) : Prop :=
  ∀i,neighborsCount (A i)≤2 ∧ neighborsCount (fun j => A j i)≤2

private theorem count_pull [Fintype V] [Fintype W] (a : W → V) (inj : Function.Injective a)
    (P : W → Bool) (Q : V → Bool) (lift : ∀w,P w=true → Q (a w)=true) :
    neighborsCount P≤neighborsCount Q := by
  apply Finset.card_le_card_of_injOn a
  · intro w h; simpa using lift w (Finset.mem_filter.mp h).2
  · exact inj.injOn

theorem bounded_pull [Fintype V] [Fintype W] (G : Graph W) (A : Graph V) (bound : Bounded A)
    (a b : W → V) (ia : Function.Injective a) (ib : Function.Injective b)
    (lift : ∀i j,G i j=true → A (a i) (b j)=true) : Bounded G := by
  intro i
  exact ⟨(count_pull b ib _ _ (lift i)).trans (bound (a i)).1,
    (count_pull a ia _ _ (fun j => lift j i)).trans (bound (b i)).2⟩

def clean [DecidableEq V] (A : Graph V) : Graph V := fun i j => decide (i≠j) && A i j

theorem clean_bounded [Fintype V] [DecidableEq V] (A : Graph V) (bound : Bounded A) :
    Bounded (clean A) :=
  bounded_pull _ _ bound id id Function.injective_id Function.injective_id
    (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)

theorem clean_iff [DecidableEq V] [Nontrivial V] (A : Graph V) : HasTour (clean A) ↔ HasTour A := by
  constructor
  · rintro ⟨p,edges,tour⟩
    exact ⟨p,fun i => (Bool.and_eq_true_iff.mp (edges i)).2,tour⟩
  · rintro ⟨p,edges,tour⟩
    refine ⟨p,fun i => Bool.and_eq_true_iff.mpr ⟨?_,edges i⟩,tour⟩
    exact decide_eq_true (Ne.symm (tour.apply_ne Set.nontrivial_univ (Set.mem_univ i)))

def rename (e : V ≃ W) (A : Graph V) : Graph W := fun i j => A (e.symm i) (e.symm j)

theorem rename_cover (e : V ≃ W) (A : Graph V) (p : Perm V) :
    Cover (rename e A) (e.permCongr p) ↔ Cover A p := by
  constructor
  · intro h i
    simpa [rename,Equiv.permCongr_apply] using h (e i)
  · intro h i
    simpa [rename,Equiv.permCongr_apply] using h (e.symm i)

theorem rename_iff (e : V ≃ W) (A : Graph V) : HasTour (rename e A) ↔ HasTour A := by
  constructor
  · rintro ⟨q,edges,tour⟩
    obtain ⟨p,rfl⟩ := e.permCongr.surjective q
    exact ⟨p,(rename_cover e A p).mp edges,(TourSwitchPresentation.conjugate_tour e p).mp tour⟩
  · rintro ⟨p,edges,tour⟩
    exact ⟨_,(rename_cover e A p).mpr edges,(TourSwitchPresentation.conjugate_tour e p).mpr tour⟩

abbrev Board (n : ℕ) := Graph (Fin n)

def Critical (A : Board n) (i j : Fin n) : Prop :=
  neighbors (A i)=[j] ∨ neighbors (fun k => A k j)=[i]

instance (A : Board n) (i j : Fin n) : Decidable (Critical A i j) := by unfold Critical; infer_instance

private theorem unique_mem (P : Fin n → Bool) (j : Fin n) (h : neighbors P=[j]) :
    P j=true ∧ ∀k,P k=true → k=j := by
  constructor
  · apply (TourSwitchParse.mem_neighbors ..).mp
    simp [h]
  · intro k hk
    simpa [h] using (TourSwitchParse.mem_neighbors ..).mpr hk

theorem critical_spec (A : Board n) (i j : Fin n) (crit : Critical A i j) :
    A i j=true ∧ ∀p : Perm (Fin n),Cover A p → p i=j := by
  rcases crit with row|col
  · obtain ⟨arc,unique⟩ := unique_mem _ _ row
    exact ⟨arc,fun p c => unique _ (c i)⟩
  · obtain ⟨arc,unique⟩ := unique_mem _ _ col
    refine ⟨arc,fun p c => ?_⟩
    have prev := unique (p.symm j) (by simpa using c (p.symm j))
    rw [←prev,p.apply_symm_apply]

def chooseEdge (A : Board n) : Option (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).find? (fun t => decide (Critical A t.1 t.2))

theorem chosen (A : Board n) {e : Fin n × Fin n} (h : chooseEdge A=some e) : Critical A e.1 e.2 :=
  of_decide_eq_true (List.find?_some (p:=fun t : Fin n × Fin n => decide (Critical A t.1 t.2)) h)

theorem no_edge (A : Board n) (no : chooseEdge A=none) (i j : Fin n) : ¬Critical A i j := by
  apply of_decide_eq_false
  apply Bool.eq_false_iff.mpr
  exact List.find?_eq_none.mp no (i,j) (by simp)

def shrink (A : Board (n+1)) (v : Fin (n+1)) (u : Fin n) : Board n :=
  contract (rename (finSuccEquiv' v) A) u

theorem shrink_bounded (A : Board (n+1)) (v : Fin (n+1)) (u : Fin n) (bound : Bounded A) :
    Bounded (shrink A v u) :=
  bounded_pull _ _ bound ((finSuccEquiv' v).symm ∘ exit u) ((finSuccEquiv' v).symm ∘ some)
    ((finSuccEquiv' v).symm.injective.comp (exit_injective u))
    ((finSuccEquiv' v).symm.injective.comp (Option.some_injective _)) (fun _ _ h => h)

theorem shrink_iff (A : Board (n+1)) (i j : Fin (n+1)) (u : Fin n)
    (crit : Critical A i j) (address : finSuccEquiv' j i=some u) : HasTour (shrink A j u) ↔ HasTour A := by
  let e := finSuccEquiv' j
  have entry : e.symm (some u)=i := e.symm_apply_eq.mpr address.symm
  have gone : e.symm none=j := finSuccEquiv'_symm_none _
  obtain ⟨arc,forced⟩ := critical_spec A i j crit
  refine (contract_iff (rename e A) u (by simpa [rename,entry,gone] using arc) ?_).trans (rename_iff e A)
  intro q covers
  obtain ⟨p,rfl⟩ := e.permCongr.surjective q
  have eq := forced p ((rename_cover e A p).mp covers)
  simp [Equiv.permCongr_apply,entry,eq,e,finSuccEquiv'_at]

theorem neighbor_length (P : Fin n → Bool) : (neighbors P).length=neighborsCount P := by
  classical
  rw [←List.toFinset_card_of_nodup (TourSwitchParse.neighbors_nodup P)]
  congr 1
  ext i
  simp [neighborsCount]

private theorem exact_two (P : Fin n → Bool) (i : Fin n) (existsEdge : P i=true)
    (noSingle : ∀j,neighbors P≠[j]) (bound : neighborsCount P≤2) : (neighbors P).length=2 := by
  rw [←neighbor_length] at bound
  have mem := (TourSwitchParse.mem_neighbors ..).mpr existsEdge
  cases h : neighbors P with
  | nil => simp [h] at mem
  | cons first tail =>
    cases tail with
    | nil => exact (noSingle first h).elim
    | cons second rest =>
      simp only [h,List.length_cons] at bound
      simp only [List.length_cons]
      omega

theorem terminal (A : Board n) (pos : 0<n) (diag : ∀i,A i i=false) (bound : Bounded A)
    (no : chooseEdge A=none) (yes : HasTour A) : Regular A := by
  obtain ⟨p,edges,_⟩ := yes
  refine ⟨pos,diag,fun i => exact_two _ (p i) (edges i) (fun j h => no_edge A no i j (Or.inl h)) (bound i).1,?_⟩
  intro j
  exact exact_two _ (p.symm j) (by simpa using edges (p.symm j))
    (fun i h => no_edge A no i j (Or.inr h)) (bound j).2

end PhysicalPnp.TourSwitchRegularization
