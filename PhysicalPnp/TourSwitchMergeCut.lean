import PhysicalPnp.TourSwitchMerge

/-! On a rejected board, the orbit of a single vertex gives a binary
certificate. Its verifier reads the coloring once at each successor and
at both ends of each offered pair. -/
namespace PhysicalPnp.TourSwitchMerge
open Equiv Equiv.Perm

def ClosedCut (p : Permutation n) (es : List (Pair n)) (color : Fin n→Bool) : Prop :=
  (∃a,color a=true) ∧ (∃b,color b=false) ∧
    (∀i,color (p i)=color i) ∧ ∀e∈es,color e.1=color e.2

def checkCut (p : Permutation n) (es : List (Pair n)) (color : Fin n→Bool) : Bool :=
  let vertices:=List.finRange n
  vertices.any color && vertices.any (fun b=>!(color b)) &&
    vertices.all (fun i=>color (p i)==color i) && es.all (fun e=>color e.1==color e.2)

theorem checkCut_spec (p : Permutation n) (es : List (Pair n)) (color : Fin n→Bool) :
    checkCut p es color=true ↔ ClosedCut p es color := by
  simp [checkCut,ClosedCut,and_assoc]

private theorem constant_on_orbit (p : Permutation n) (color : Fin n→Bool)
    (step : ∀i,color (p i)=color i) {a b : Fin n} (h : p.SameCycle a b) : color a=color b := by
  obtain ⟨k,rfl⟩:=h.exists_nat_pow_eq
  clear h
  induction k with
  | zero=>rfl
  | succ k ih=>rw [pow_succ',mul_apply,step]; exact ih

private theorem stable_after (p : Permutation n) (s : List (Pair n)) (color : Fin n→Bool)
    (step : ∀i,color (p i)=color i) (ends : ∀e∈s,color e.1=color e.2) :
    ∀i,color (applyPairs p s i)=color i := by
  induction s generalizing p with
  | nil=>exact step
  | cons e es ih=>
    apply ih (switch p e) _ (fun f hf=>ends f (by simp [hf]))
    intro i
    rw [switch,mul_apply,step]
    by_cases a : i=e.1
    · simpa only [a,Equiv.swap_apply_left] using (ends e (by simp)).symm
    by_cases b : i=e.2
    · simpa only [b,Equiv.swap_apply_right] using ends e (by simp)
    rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem ClosedCut.blocks {p : Permutation n} {es : List (Pair n)} {color : Fin n→Bool}
    (cut : ClosedCut p es color) (s : List (Pair n)) (sub : s.Sublist es) :
    ¬(applyPairs p s).IsCycleOn Set.univ := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,step,ends⟩:=cut
  intro tour
  have invariant:=stable_after p s color step (fun e he=>ends e (sub.subset he))
  have same:=constant_on_orbit _ _ invariant ((tour_iff _).1 tour a b)
  simp [ha,hb] at same

def colors (p : Permutation n) (es : List (Pair n)) (a : Fin n) : Vector Bool n :=
  let v:=(merge (initial p) es).table
  Vector.ofFn (fun j=>(walk v j n a).value)

theorem colors_spec (p : Permutation n) (es : List (Pair n)) (a i : Fin n) :
    (colors p es a).get i=true ↔ (applyPairs p (merge (initial p) es).chosen).SameCycle a i := by
  have h:=(summary _ p (initial_stores p) es).stored
  simpa [colors,Vector.get] using walk_orbit _ _ h a i

theorem none_cut (p : Permutation n) (es : List (Pair n)) (a : Fin n) (no : solve p es=none) :
    ClosedCut p es (colors p es a).get := by
  let q:=applyPairs p (merge (initial p) es).chosen
  let color:=(colors p es a).get
  have spec (i) : color i=true ↔ q.SameCycle a i := colors_spec p es a i
  have h:=summary _ p (initial_stores p) es
  have stable {i j : Fin n} (same : q.SameCycle i j) : color i=color j := by
    apply Bool.eq_iff_iff.mpr
    exact (spec i).trans ((Iff.intro (fun u=>u.trans same) (fun u=>u.trans same.symm)).trans (spec j).symm)
  refine ⟨⟨a,(spec a).2 SameCycle.rfl⟩,?_,fun i=>(stable (h.initialCycles SameCycle.rfl.apply_right)).symm,
    fun e he=>stable (h.endpoints e he)⟩
  by_contra! all_true
  have active (i) : color i=true := by
    cases eq : color i with
    | false=>exact (all_true i eq).elim
    | true=>rfl
  have whole : q.IsCycleOn Set.univ :=
    (tour_iff _).2 (fun i j=>((spec i).1 (active i)).symm.trans ((spec j).1 (active j)))
  exact (none_iff p es).1 no _ h.choices whole

theorem none_iff_cut (p : Permutation n) (es : List (Pair n)) (nonempty : 0<n) :
    solve p es=none ↔ ∃color : Vector Bool n,checkCut p es color.get=true := by
  constructor
  · intro no
    exact ⟨colors p es ⟨0,nonempty⟩,(checkCut_spec ..).2 (none_cut p es _ no)⟩
  · rintro ⟨color,valid⟩
    exact (none_iff p es).2 ((checkCut_spec ..).1 valid).blocks

end PhysicalPnp.TourSwitchMerge
