import PhysicalPnp.TourSwitchAffinePrime
import PhysicalPnp.TourSwitchThreeRegular
import PhysicalPnp.TourSwitchRawBranch

/-! The chart may use arbitrary public vertex numbers. Every adjacency
bit can be checked against the supplied labeling and coefficients.
For one layer, the ordinary loop-free input convention imposes an
additional diagonal condition. -/
namespace PhysicalPnp.TourSwitchAffinePrime
open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchParse (Matrix Regular)
open TourSwitchMerge (Table Stores)
open private length_two from PhysicalPnp.TourSwitchThreeRegular

variable {m p n : ℕ} [Fact p.Prime]

def numbering (m p : ℕ) [Fact p.Prime] : Fin ((m+1)*p) ≃ Vertex m p :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (ZMod.finEquiv p).toEquiv)

def Presents (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) : Prop :=
  ∀u v,A u v=edge H (e u) (e v)

def checkChart (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) : Bool :=
  let sites:=List.finRange n
  sites.all (fun u=>sites.all (fun v=>A u v==edge H (e u) (e v)))

omit [Fact p.Prime] in
theorem checkChart_iff (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) :
    checkChart A e H=true ↔ Presents A e H := by simp [checkChart,Presents]

def numbered (e : Fin n ≃ Vertex m p) (H : Chart m p) (use : Flags m) : Perm (Fin n) :=
  e.symm.permCongr (lift (matching H use))

theorem numbered_step (e : Fin n ≃ Vertex m p) (H : Chart m p) (use : Flags m) (u : Fin n) :
    e (numbered e H use u)=(finRotate _ (e u).1,H.a (e u).1*(e u).2+offset H use (e u).1) := by
  simp [numbered,Equiv.permCongr_apply,lift,matching]

omit [Fact p.Prime] in
private theorem cover_iff {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p}
    (present : Presents A e H) (q : Perm (Fin n)) : Cover H (e.permCongr q) ↔ TourSwitchParse.Cover A q := by
  constructor
  · intro cover u
    rw [present]
    simpa [Equiv.permCongr_apply] using cover (e u)
  · intro cover v
    obtain ⟨u,rfl⟩:=e.surjective v
    simpa [Equiv.permCongr_apply] using (present u (q u)).symm.trans (cover u)

theorem matrix_iff_slope {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p} (present : Presents A e H) :
    TourSwitchRawBranch.Hamiltonian A ↔ slope H=1 := by
  rw [←tour_iff_slope]
  constructor
  · rintro ⟨q,valid,cycle⟩
    exact ⟨_,(cover_iff present q).2 valid,(TourSwitchPresentation.conjugate_tour e q).2 cycle⟩
  · rintro ⟨q,valid,cycle⟩
    obtain ⟨t,rfl⟩:=e.permCongr.surjective q
    exact ⟨t,(cover_iff present t).1 valid,(TourSwitchPresentation.conjugate_tour e t).1 cycle⟩

def graphSolve (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) : Option (Table n) :=
  if checkChart A e H then (select H).map (fun b=>TourSwitchMerge.initial (numbered e H (firstOnly b))) else none

theorem graph_sound (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) (v : Table n)
    (hit : graphSolve A e H=some v) :
    ∃q : Perm (Fin n),Stores v q ∧ TourSwitchParse.Cover A q ∧ q.IsCycleOn Set.univ := by
  by_cases good : checkChart A e H=true
  · simp only [graphSolve,if_pos good] at hit
    obtain ⟨b,chosen,rfl⟩:=Option.map_eq_some'.mp hit
    have valid:=select_sound H chosen
    let q:=numbered e H (firstOnly b)
    have same : e.permCongr q=selected H b := by
      apply Equiv.ext
      intro u
      simp [q,numbered,selected,Equiv.permCongr_apply]
    exact ⟨q,TourSwitchMerge.initial_stores q,(cover_iff ((checkChart_iff A e H).1 good) q).1 (same ▸ valid.1),
      (TourSwitchPresentation.conjugate_tour e q).1 (same ▸ valid.2)⟩
  · simp [graphSolve,good] at hit

theorem graph_complete (A : Matrix n) (e : Fin n ≃ Vertex m p) (H : Chart m p) :
    (graphSolve A e H).isSome=true ↔ Presents A e H ∧ TourSwitchRawBranch.Hamiltonian A := by
  by_cases good : checkChart A e H=true
  · have present:=(checkChart_iff A e H).1 good
    rw [matrix_iff_slope present]
    simpa [graphSolve,good,present] using select_slope H
  · simp [graphSolve,good,←checkChart_iff]

theorem regular_iff {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p} (present : Presents A e H) :
    Regular A ↔ ∀u,A u u=false := by
  refine ⟨fun h=>h.diagonal,?_⟩
  intro diagonal
  let s:=numbered e H (fun _=>false)
  let t:=numbered e H (fun _=>true)
  have base u : e (s u)=(finRotate _ (e u).1,H.a (e u).1*(e u).2+H.b (e u).1) := numbered_step ..
  have other u : e (t u)=(finRotate _ (e u).1,H.a (e u).1*(e u).2+H.c (e u).1) := numbered_step ..
  have diff (u) : s u≠t u := by
    intro eq
    have both:=congrArg Prod.snd ((base u).symm.trans ((congrArg e eq).trans (other u)))
    exact H.different _ (add_left_cancel both)
  have row (u v) : A u v=true ↔ v=s u ∨ v=t u := by
    rw [present,edge,decide_eq_true_eq]
    constructor
    · rintro ⟨step,h|h⟩
      · exact Or.inl (e.injective ((Prod.ext step h).trans (base u).symm))
      · exact Or.inr (e.injective ((Prod.ext step h).trans (other u).symm))
    · rintro (rfl|rfl)
      · rw [base]; exact ⟨rfl,Or.inl rfl⟩
      · rw [other]; exact ⟨rfl,Or.inr rfl⟩
  have positive:= (e.symm (0,0)).isLt
  refine ⟨by omega,diagonal,fun i=>length_two _ _ _ (diff i) (row i),?_⟩
  intro j
  have ne : s.symm j≠t.symm j := by
    intro eq
    apply diff (s.symm j)
    calc s (s.symm j)=j := s.apply_symm_apply _
         _ = t (s.symm j) := by rw [eq,t.apply_symm_apply]
  apply length_two _ _ _ ne
  intro i
  rw [row]
  exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

omit [Fact p.Prime] in
theorem diagonal_of_layers {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p}
    (present : Presents A e H) (more : 0<m) : ∀u,A u u=false := by
  intro u
  rw [present,edge]
  apply decide_eq_false
  rintro ⟨eq,_⟩
  rw [finRotate_succ_apply] at eq
  have zero : (0 : Fin (m+1))=1 := add_left_cancel (a:=(e u).1) (by simpa using eq)
  have numeric:=congrArg Fin.val zero
  simp [Fin.val_one',Nat.mod_eq_of_lt (show 1<m+1 by omega)] at numeric

theorem raw_iff {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p} (present : Presents A e H) :
    (TourSwitchRawBranch.solve (TourSwitchWord.encode A)).isSome=true ↔ (∀u,A u u=false) ∧ slope H=1 := by
  rw [TourSwitchRawBranch.solve_encode,regular_iff present,matrix_iff_slope present]

theorem raw_layers {A : Matrix n} {e : Fin n ≃ Vertex m p} {H : Chart m p}
    (present : Presents A e H) (more : 0<m) :
    (TourSwitchRawBranch.solve (TourSwitchWord.encode A)).isSome=true ↔ slope H=1 := by
  rw [raw_iff present]
  simp [diagonal_of_layers present more]

private theorem fixed_free (a b : ZMod p) :
    (∀x : ZMod p,x≠a*x+b) ↔ a=1 ∧ b≠0 := by
  constructor
  · intro all_
    have one : a=1 := by
      by_contra h
      have h' : 1-a≠0 := sub_ne_zero.mpr (Ne.symm h)
      apply all_ (b/(1-a))
      field_simp
      ring
    exact ⟨one,fun h=>all_ 0 (by simp [h])⟩
  · rintro ⟨rfl,ne⟩ x
    simpa using ne

/-- On a single layer the public diagonal test holds exactly when both
offered matchings are nonzero translations. -/
theorem single_diagonal {A : Matrix n} {e : Fin n ≃ Vertex 0 p} {H : Chart 0 p} (present : Presents A e H) :
    (∀u,A u u=false) ↔ H.a 0=1 ∧ H.b 0≠0 ∧ H.c 0≠0 := by
  have at_site (x : ZMod p) : A (e.symm (0,x)) (e.symm (0,x))=false ↔
      x≠H.a 0*x+H.b 0 ∧ x≠H.a 0*x+H.c 0 := by
    rw [present,edge]
    simp [show finRotate 1 0=0 from Subsingleton.elim _ _]
  constructor
  · intro diag
    have base:= (fixed_free (H.a 0) (H.b 0)).1 (fun x=>((at_site x).1 (diag _)).1)
    have other:=(fixed_free (H.a 0) (H.c 0)).1 (fun x=>((at_site x).1 (diag _)).2)
    exact ⟨base.1,base.2,other.2⟩
  · rintro ⟨a,b,c⟩ u
    obtain ⟨⟨i,x⟩,rfl⟩:=e.symm.surjective u
    obtain rfl : i=0 := Fin.ext (by have h:=i.isLt; omega)
    exact (at_site x).2 ⟨(fixed_free _ _).2 ⟨a,b⟩ x,(fixed_free _ _).2 ⟨a,c⟩ x⟩

theorem raw_single {A : Matrix n} {e : Fin n ≃ Vertex 0 p} {H : Chart 0 p} (present : Presents A e H) :
    (TourSwitchRawBranch.solve (TourSwitchWord.encode A)).isSome=true ↔ H.a 0=1 ∧ H.b 0≠0 ∧ H.c 0≠0 := by
  rw [raw_iff present,single_diagonal present]
  simp [slope,List.ofFn_succ]
  tauto

end PhysicalPnp.TourSwitchAffinePrime
