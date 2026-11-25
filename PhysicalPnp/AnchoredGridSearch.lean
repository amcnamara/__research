import PhysicalPnp.AnchoredGrid

/-! Recover the edge and its checkerboard subset from a supplied site order.
The search lists only horizontal and vertical unit steps in their positive
coordinate direction. -/
namespace PhysicalPnp.AnchoredGrid

open GridWitnessOrder (Site Adj Next)

private def plus (a : Fin m) : Option (Fin m) := if h:a.val+1<m then some ⟨a.val+1,h⟩ else none

private theorem plus_iff (a b : Fin m) : plus a=some b ↔ a.val+1=b.val := by
  unfold plus;split
  · simp only [Option.some.injEq];exact Fin.ext_iff
  · simp only [reduceCtorEq,false_iff];omega

private def forward (p : Site m) : List (Site m) :=
  ((plus p.1).map (fun a=>(a,p.2))).toList++((plus p.2).map (fun b=>(p.1,b))).toList

private theorem forward_iff (p q : Site m) : q∈forward p ↔
    (p.1.val+1=q.1.val ∧ p.2=q.2) ∨ (p.1=q.1 ∧ p.2.val+1=q.2.val) := by
  obtain ⟨a,b⟩:=p;obtain ⟨c,d⟩:=q
  simp [forward,Option.map_eq_some_iff,plus_iff,and_comm]

private def grid (m : ℕ) : List (Site m) := (List.finRange m).flatMap (fun a=>(List.finRange m).map (Prod.mk a))

private theorem grid_length (m : ℕ) : (grid m).length=m*m := by simp [grid,List.length_flatMap]
private theorem in_grid (p : Site m) : p∈grid m := by obtain ⟨a,b⟩:=p;simp [grid]

private def edges (m : ℕ) := (grid m).flatMap (fun p=>(forward p).map (Prod.mk p))

private theorem edges_iff (p q : Site m) : (p,q)∈edges m ↔ q∈forward p := by
  simp [edges,in_grid]

private theorem either {p q : Site m} (adj : Adj p q) : (p,q)∈edges m ∨ (q,p)∈edges m := by
  rw [edges_iff,edges_iff,forward_iff,forward_iff]
  rcases adj with ⟨h,d|d⟩|⟨h,d|d⟩
  · exact Or.inl (Or.inr ⟨h,d⟩)
  · exact Or.inr (Or.inr ⟨h.symm,d⟩)
  · exact Or.inl (Or.inl ⟨d,h⟩)
  · exact Or.inr (Or.inl ⟨d,h.symm⟩)

private theorem allowed {p q : Site m} (h : (p,q)∈edges m) : Adj p q := by
  rw [edges_iff,forward_iff] at h;rcases h with ⟨d,eq⟩|⟨eq,d⟩
  · exact Or.inr ⟨eq,Or.inl d⟩
  · exact Or.inl ⟨eq,Or.inl d⟩

private def ordered (o : Order m) (e : Site m×Site m) :=
  (min (o.symm e.1) (o.symm e.2),max (o.symm e.1) (o.symm e.2))

def candidates (o : Order m) := (edges m).map (ordered o)

/-- The bound counts position pairs against which the distance condition
can be tested, with the supplied order and its inverse available. -/
theorem candidate_count (o : Order m) : (candidates o).length≤2*(m*m) := by
  have small (p : Site m) : (forward p).length≤2:=by
    unfold forward;cases plus p.1 <;> cases plus p.2 <;> simp
  have count (xs : List (Site m)) : (xs.flatMap (fun p=>(forward p).map (Prod.mk p))).length≤2*xs.length:=by
    induction xs with
    | nil=>simp
    | cons p ps ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
                    have :=small p;omega
  simpa [candidates,edges,grid_length] using count (grid m)

private theorem members (o : Order m) (i j : Fin (m*m)) : (i,j)∈candidates o ↔ i<j ∧ Adj (o i) (o j) := by
  constructor
  · intro mem;obtain ⟨⟨p,q⟩,edge,eq⟩:=List.mem_map.mp mem
    have adj:=allowed edge
    have ne:o.symm p≠o.symm q:=by intro h;have same:=o.symm.injective h;subst q;exact GridWitnessOrder.adj_irrefl p adj
    rcases lt_or_gt_of_ne ne with h|h
    · simp only [ordered,min_eq_left h.le,max_eq_right h.le,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩:=eq;simpa using And.intro h adj
    · simp only [ordered,min_eq_right h.le,max_eq_left h.le,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩:=eq;simpa using And.intro h (GridWitnessOrder.adj_symm adj)
  · rintro ⟨lt,adj⟩;rcases either adj with e|e
    · exact List.mem_map.mpr ⟨_,e,by simp [ordered,lt.le]⟩
    · exact List.mem_map.mpr ⟨_,e,by simp [ordered,lt.le]⟩

def findEdge (o : Order m) := (candidates o).find? (fun s=> decide (m+1≤2*(s.2.val-s.1.val)))

theorem findEdge_exists (o : Order m) (hm : 2≤m) : (findEdge o).isSome=true := by
  obtain ⟨i,j,lt,e,large⟩:=long_edge o hm
  cases h:findEdge o with
  | some=>rfl
  | none=>
    have miss:=List.find?_eq_none.mp h (i,j) ((members o i j).mpr ⟨lt,e⟩)
    simp [large] at miss

theorem findEdge_spec (o : Order m) {s} (got : findEdge o=some s) :
    s.1<s.2 ∧ Adj (o s.1) (o s.2) ∧ m+1≤2*(s.2.val-s.1.val) := by
  obtain ⟨i,j⟩:=s
  obtain ⟨lt,edge⟩:=(members o i j).mp (List.mem_of_find?_eq_some got)
  have test:=@List.find?_some _ (fun s : Fin (m*m)×Fin (m*m)=>decide (m+1≤2*(s.2.val-s.1.val))) _ _ got
  exact ⟨lt,edge,of_decide_eq_true test⟩

/-- Data-producing version of the all-orders theorem. -/
def produce (o : Order m) (hm : 2≤m) : Certificate o ((m-10)/4) := by
  let s:=(findEdge o).get (findEdge_exists o hm)
  have got:findEdge o=some s:=(Option.some_get _).symm
  obtain ⟨lt,e,gap⟩:=findEdge_spec o got
  have avail:=space o e
  exact ⟨s.1,s.2,lt,e,gap,freeSites o s.1 s.2,by omega,fun _ h=>inside o h,fun _ h=>(clear o h).1,
    fun _ h=>(clear o h).2,fun _ h _ k=>separated o h k⟩

end PhysicalPnp.AnchoredGrid
