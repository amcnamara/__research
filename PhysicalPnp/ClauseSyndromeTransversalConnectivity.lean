import PhysicalPnp.ClauseSyndromeTransversalSelector
import PhysicalPnp.ClauseEqualityQuotientWork

/-! Detect connected label boards by a previously metered union-of-classes
pass on the actual cell list. Vertex zero means an empty rail. The other
vertices already have compact indices in the public label dictionary. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

namespace Graph

open ClauseEqualityQuotient (Pair read compile rep Agrees)

def node (a : Signal r) : Fin (r+1) := if h : a.Nonempty then (a.min' h).succ else 0
def pairs (cs : List (Cell r)) : List (Pair (r+1)) := cs.map (fun c=>(node c.left,node c.right))
def paint (s : Signal r) : Fin (r+1)→Bool := Fin.cases false (fun i=>decide (i∈s))

private theorem paint_node (s a : Signal r) (tiny : a.card≤1) :
    paint s (node a)=true ↔ ∃i∈s,i∈a := by
  by_cases h : a.Nonempty
  · rw [node,dif_pos h]
    change decide (a.min' h∈s)=true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun inside=>⟨_,inside,a.min'_mem h⟩,
      fun ⟨i,inside,present⟩=>(Finset.card_le_one.mp tiny i present _ (a.min'_mem h)) ▸ inside⟩
  · have z := Finset.not_nonempty_iff_eq_empty.mp h
    simp [node,h,paint,z]

theorem closed_iff (cs : List (Cell r)) (axes : Axis.Aligned cs) (s : Signal r) :
    Closed cs s ↔ Agrees (pairs cs) (paint s) := by
  constructor
  · intro h i j e
    obtain ⟨c,hc,eq⟩:=List.mem_map.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
    exact Bool.eq_iff_iff.mpr ((paint_node s c.left (axes c hc).1).trans
      ((h c hc).trans (paint_node s c.right (axes c hc).2).symm))
  · intro h c hc
    have eq := h _ _ (List.mem_map_of_mem (f:=fun c : Cell r=>(node c.left,node c.right)) hc)
    exact (paint_node s c.left (axes c hc).1).symm.trans
      ((Bool.eq_iff_iff.mp eq).trans (paint_node s c.right (axes c hc).2))

def component (cs : List (Cell r)) (root : Fin (r+1)) : Signal r :=
  Finset.univ.filter fun i=>rep (pairs cs) i.succ=root

@[simp] theorem mem_component (cs : List (Cell r)) (root : Fin (r+1)) (v : Fin r) :
    v∈component cs root ↔ rep (pairs cs) v.succ=root := by simp [component]

theorem closed_component (cs : List (Cell r)) (axes : Axis.Aligned cs) (root : Fin (r+1))
    (away : rep (pairs cs) 0≠root) : Closed cs (component cs root) := by
  apply (closed_iff cs axes _).mpr
  have color (v : Fin (r+1)) :
      paint (component cs root) v=decide (rep (pairs cs) v=root) := by
    refine Fin.cases ?_ (fun i=>?_) v
    · simp [paint,away]
    · simp [paint,component]
  intro i j edge
  rw [color,color,ClauseEqualityQuotient.model_agrees _ _ _ edge]

theorem constant (cs : List (Cell r)) (axes : Axis.Aligned cs) {s : Signal r} (shut : Closed cs s)
    {i j : Fin (r+1)} (same : rep (pairs cs) i=rep (pairs cs) j) : paint s i=paint s j :=
  (ClauseEqualityQuotient.rep_iff (pairs cs) i j).mp same (paint s) ((closed_iff cs axes s).mp shut)

theorem inside_component (cs : List (Cell r)) (axes : Axis.Aligned cs) {s : Signal r}
    (closed : Closed cs s) {i : Fin r} (inside : i∈s) :
    component cs (rep (pairs cs) i.succ) ⊆ s ∧ rep (pairs cs) 0≠rep (pairs cs) i.succ := by
  have yes : paint s i.succ=true := by simp [paint,inside]
  constructor
  · intro j hm
    have eq := (constant cs axes closed ((mem_component ..).mp hm)).trans yes
    simpa only [paint,Fin.cases_succ,decide_eq_true_eq] using eq
  · intro zero
    exact Bool.noConfusion ((constant cs axes closed zero).trans yes)

private def constantTags [BEq α] : List α → Bool
  | []=>true
  | a::rest=>rest.all (· == a)

/-- Materialize the representative vector once. The final scan compares
only indices of nonzero signals, so an isolated ground node costs no capacity. -/
def joined (cs : List (Cell r)) : Bool :=
  let tags := compile (pairs cs)
  let keys := (List.finRange r).map (fun i=>read tags i.succ)
  constantTags keys

private theorem constant_list {α : Type*} [BEq α] [LawfulBEq α] (xs : List α) :
    constantTags xs=true ↔ ∀a∈xs,∀b∈xs,a=b := by
  cases xs with
  | nil => simp [constantTags]
  | cons a xs =>
    simp only [constantTags,List.all_eq_true,beq_iff_eq]
    constructor
    · intro h i hi j hj
      rcases List.mem_cons.mp hi with rfl|u <;> rcases List.mem_cons.mp hj with rfl|v
      · rfl
      · exact (h j v).symm
      · exact h i u
      · exact (h i u).trans (h j v).symm
    · intro h i hi
      exact h i (List.mem_cons_of_mem _ hi) a List.mem_cons_self

theorem joined_tags (cs : List (Cell r)) : joined cs=true ↔
    ∀i j : Fin r, rep (pairs cs) i.succ=rep (pairs cs) j.succ := by
  simp only [joined,constant_list,List.mem_map,List.mem_finRange,true_and]
  constructor
  · intro h i j
    exact h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  · rintro h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h i j

/-- Precisely ordinary undirected connectivity between the label vertices,
with paths allowed to run through the common zero rail. -/
theorem joined_paths (cs : List (Cell r)) : joined cs=true ↔ ∀i j : Fin r,
    ClauseEqualityQuotient.Connected (pairs cs) i.succ j.succ := by
  simp only [joined_tags,ClauseEqualityQuotient.rep_iff_connected]

theorem joined_iff (cs : List (Cell r)) (axes : Axis.Aligned cs) : joined cs=true ↔ Cohesive cs := by
  rw [joined_tags]
  constructor
  · intro eq s closed
    by_cases empty : s=∅
    · exact Or.inl empty
    · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr empty
      right
      exact Finset.eq_univ_of_forall fun j=>
        (inside_component cs axes closed hi).1 ((mem_component ..).mpr (eq j i))
  · intro cohesive i j
    by_contra diff
    have impossible (a b : Fin r) (ne : rep (pairs cs) a.succ≠rep (pairs cs) b.succ)
        (away : rep (pairs cs) 0≠rep (pairs cs) a.succ) : False := by
      let part := component cs (rep (pairs cs) a.succ)
      have ma : a∈part := (mem_component ..).mpr rfl
      have mb : b∉part := fun h=>ne (((mem_component ..).mp h).symm)
      rcases cohesive part (closed_component cs axes _ away) with zero|all_
      · simp [zero] at ma
      · exact mb (all_ ▸ Finset.mem_univ _)
    by_cases a : rep (pairs cs) 0=rep (pairs cs) i.succ
    · exact impossible j i (Ne.symm diff) (fun b=>diff (a.symm.trans b))
    · exact impossible i j diff a

theorem join_work (cs : List (Cell r)) : (ClauseEqualityQuotient.report (pairs cs)).work=
    2*(r+1)+1+cs.length*(4*(r+1)+8) := by simp [ClauseEqualityQuotient.report_work,pairs]

end Graph

/-- The executable public connectivity recognizer suffices for the one-word
decoder and the exact once-for-all fixed-rail test. -/
theorem tested_solve (cs : List (Cell r)) (ok : Graph.joined (Independent.axisCells cs)=true)
    (t : Signal r) : (solve cs t).isSome=true ↔ t∈outputs cs :=
  connected_solve cs ((Graph.joined_iff _ (Independent.aligned cs)).mp ok) t

theorem tested_install (cs : List (Cell r)) (ok : Graph.joined (Independent.axisCells cs)=true) :
    (install cs).isSome=true ↔ ∃ps,ps.map Prod.fst=cs ∧ covers ps=true :=
  optimal_connected cs ((Graph.joined_iff _ (Independent.aligned cs)).mp ok)

end PhysicalPnp.ClauseSyndrome.Transversal
