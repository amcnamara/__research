import PhysicalPnp.ClauseSyndromeReplica

/-! Put every selected left column on the first copy and every selected
right column on the second. An arbitrary binary column sum thereby has a
legal simultaneous setting, even when both columns come from the same cell. -/
namespace PhysicalPnp.ClauseSyndrome.Replica

open scoped symmDiff

theorem split_span (cs : List (Cell r)) (t : Signal r) (inside : t∈span (columns cs)) :
    ∃u∈outputs cs,∃v∈outputs cs,u ∆ v=t := by
  induction cs generalizing t with
  | nil=>exact ⟨∅,by simp [outputs],∅,by simp [outputs],by simpa [columns,span,eq_comm] using inside⟩
  | cons c cs ih=>
    change t∈span (c.left::c.right::columns cs) at inside
    have build (a b : Choice) (old : c.read b ∆ (c.read a ∆ t) ∈span (columns cs)) :
        ∃u∈outputs (c::cs),∃v∈outputs (c::cs),u ∆ v=t := by
      obtain ⟨s,hs,z,hz,eq⟩:=ih _ old
      refine ⟨c.read a ∆ s,(mem_cons ..).mpr ⟨a,by simpa⟩,c.read b ∆ z,(mem_cons ..).mpr ⟨b,by simpa⟩,?_⟩
      calc
        _ = c.read a ∆ (c.read b ∆ (s ∆ z)) := by ac_rfl
        _ = _ := by rw [eq]; simp
    rcases (mem_span_cons ..).mp inside with noLeft|left
    · rcases (mem_span_cons ..).mp noLeft with neither|right
      · exact build .off .off (by simpa [Cell.read])
      · exact build .off .right (by simpa [Cell.read])
    · rcases (mem_span_cons ..).mp left with onlyLeft|both
      · exact build .left .off (by simpa [Cell.read])
      · exact build .left .right both

private theorem off_prefix (cs tail : List (Cell r)) : outputs tail⊆outputs (cs++tail) := by
  induction cs with
  | nil=>exact fun _ h=>h
  | cons c cs ih=>intro s h; exact (mem_cons ..).mpr ⟨.off,by simpa [Cell.read] using ih h⟩

theorem feasible (cs : List (Cell r)) (t : Signal r) (k : ℕ) (room : 2≤k) (inside : t∈span (columns cs)) :
    t∈outputs (copies cs k) := by
  induction k,room using Nat.le_induction with
  | base=>
    obtain ⟨u,one,v,two,rfl⟩:=split_span cs t inside
    obtain ⟨xs,hx⟩:=(reachable ..).mp one
    obtain ⟨ys,hy⟩:=(reachable ..).mp two
    simpa [copies,List.replicate_succ] using
      ((reachable (cs++cs) _).mpr ⟨xs++ys,reading_append _ _ _ _ _ _ hx hy⟩)
  | succ k _ ih=>exact off_prefix cs (copies cs k) ih

private theorem columns_subset (cs : List (Cell r)) (k : ℕ) : span (columns (copies cs k))⊆span (columns cs) := by
  induction k with
  | zero=>
    intro t h
    have eq:t=∅:=by simpa [copies,columns,span] using h
    exact eq ▸ zero_span _
  | succ k ih=>
    intro t h
    change t∈span (columns (cs++copies cs k)) at h
    rw [columns,List.flatMap_append] at h
    obtain ⟨a,ha,old⟩:=(span_split _ _ _).mp h
    simpa using span_add _ _ _ ha (ih old)

theorem support (cs : List (Cell r)) (k : ℕ) (room : 2≤k) : outputs (copies cs k)=span (columns cs) :=
  Finset.Subset.antisymm ((outputs_span _).trans (columns_subset cs k)) (fun _ h=>feasible cs _ k room h)

end PhysicalPnp.ClauseSyndrome.Replica
