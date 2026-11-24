import PhysicalPnp.TourSwitchTranslationChart
import PhysicalPnp.TourSwitchThreeRegular

/-! There are equally many lanes and layers on both files, growing as
2m+3. Both options at every layer are distinct, and each relative switch
moves through all lanes. Flipping the orientation of one entire layer
changes the raw Hamiltonian answer. -/
namespace PhysicalPnp.TourSwitchTranslation

open TourSwitchLayers
open private length_two from PhysicalPnp.TourSwitchThreeRegular

theorem linked_consecutive (f : Bool) (r : Lane s) : linked ⟨f,r,r+1⟩=true := by
  cases f <;> simp [linked,delta,signed,inverse_iff,add_comm]

private theorem distinct_targets (c : Layer s) (i : Lane s) (ne : c.first≠c.second) :
    (c.motion false).perm i ≠ (c.motion true).perm i := by
  change signed c.negative i+c.first≠signed c.negative i+c.second
  simpa using ne

/-- The raw adjacency promise used by the degree-two file readers. -/
theorem regular (cs : Fin (b+1)→Layer s) (hb : 0<b) (different : ∀i,(cs i).first≠(cs i).second) :
    TourSwitchParse.Regular (matrix cs) := by
  let e:=numbering b s
  let p:=e.permCongr (path cs fun _=>false)
  let q:=e.permCongr (path cs fun _=>true)
  have distinct (u : Fin (size b s)) : p u≠q u := by
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective u
    intro eq
    have eq' := congrArg (fun v=> (e.symm v).2) eq
    exact distinct_targets (cs i) a (different i) (by simpa [p,q,Equiv.permCongr_apply,path,lift] using eq')
  have row (u v : Fin (size b s)) : matrix cs u v=true ↔ v=p u ∨ v=q u := by
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective u
    obtain ⟨⟨j,d⟩,rfl⟩ := e.surjective v
    simp [matrix,edge,p,q,e,Equiv.permCongr_apply,path,lift,Prod.mk.injEq,and_or_left]
  refine ⟨by unfold size; positivity,?_,fun i=>length_two _ _ _ (distinct i) (row i),?_⟩
  · intro u
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective u
    simp only [matrix,e,Equiv.symm_apply_apply,edge]
    apply decide_eq_false
    rintro ⟨h,_⟩
    rw [finRotate_succ_apply] at h
    have eq : (0 : Fin (b+1))=1 := add_left_cancel (a:=i) (by simpa using h)
    have vals := congrArg Fin.val eq
    simp [Fin.val_one',Nat.mod_eq_of_lt (show 1<b+1 by omega)] at vals
  · intro j
    have diff : p.symm j ≠ q.symm j := by
      intro clash
      apply distinct (p.symm j)
      rw [p.apply_symm_apply,clash,q.apply_symm_apply]
    apply length_two _ _ _ diff
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

abbrev index (m : ℕ) := 2*m+2

def matched (m : ℕ) (yes : Bool) (i : Fin (index m+1)) : Layer (index m) :=
  ⟨!yes && decide (i=0),0,1⟩

theorem matched_linked (m : ℕ) (yes : Bool) (i) : linked (matched m yes i)=true := by
  simpa [matched] using linked_consecutive (!yes && decide (i=0)) (0 : Lane (index m))

theorem matched_regular (m : ℕ) (yes : Bool) : TourSwitchParse.Regular (matrix (matched m yes)) := by
  apply regular _ (by unfold index; omega)
  intro i
  change (0 : Fin (index m+1)) ≠ 1
  intro h
  have := congrArg Fin.val h
  simp [index,Fin.val_one'] at this

private theorem trace_zero (cs : Fin n→Layer s) (f : Fin n→Bool)
    (h : ∀i,(cs i).motion (f i)=unitMotion s) : trace cs f=unitMotion s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace,h 0,ih _ _ (fun i=>h i.succ)]
    simp [unitMotion,followed,signed]

private theorem trace_positive (cs : Fin n→Layer s) (f : Fin n→Bool)
    (h : ∀i,(cs i).negative=false) : (trace cs f).negative=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [trace,followed,Layer.motion,h,ih _ _ (fun i=>h i.succ)]

theorem matched_tour (m : ℕ) (yes : Bool) : Tour (matched m yes) ↔ yes=true := by
  cases yes
  · simp only [Bool.false_eq_true,iff_false]
    rintro ⟨p,cov,tour⟩
    obtain ⟨f,rfl⟩ := extract _ (matched_linked m false) _ cov
    have circ := (path_tour _ f).1 tour
    have tail := trace_positive (fun i=>matched m false i.succ) (fun i=>f i.succ)
      (fun i=>by simp [matched,Fin.succ_ne_zero])
    have neg : (trace (matched m false) f).negative=true := by
      change ((matched m false 0).negative ^^ (trace (fun i=>matched m false i.succ) (fun i=>f i.succ)).negative) = true
      rw [tail]
      rfl
    have test := (accepts_iff _).2 circ
    simp [accepts,neg,index] at test
  · constructor
    · intro; rfl
    · intro _
      let f : Fin (index m+1)→Bool := fun i=>decide (i=0)
      refine ⟨path _ f,path_cover _ f,(path_tour _ f).2 ?_⟩
      have tail := trace_zero (fun i=>matched m true i.succ) (fun i=>f i.succ)
        (fun i=>by simp [f,matched,Layer.motion,Layer.pick,unitMotion,Fin.succ_ne_zero])
      have eq : trace (matched m true) f=⟨false,1⟩ := by
        rw [trace,tail]
        simp [followed,Layer.motion,matched,Layer.pick,f,unitMotion,signed]
      rw [eq,rotation_iff,inverse_iff]
      exact isUnit_one

theorem matched_length (m : ℕ) (yes : Bool) : (word (matched m yes)).length=(2*m+3)^4 := by
  rw [word,TourSwitchWord.encode_length]; unfold size index; ring

end PhysicalPnp.TourSwitchTranslation
