import PhysicalPnp.ClauseSyndromeQuotientPrepare

/-! Exactly the cells with at most one distinct nonzero reading are binary.
Projected binary cells remain binary. A board made entirely of them loses
all its cells, while a board with no available binary cell is unchanged. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient

open scoped symmDiff

theorem binary_iff (c : Cell r) :
    (binary c).isSome=true ↔ c.right=∅ ∨ c.right=c.left ∨ c.left=∅ := by
  by_cases a : c.right=∅ <;> by_cases b : c.right=c.left <;> by_cases d : c.left=∅ <;>
    simp [binary,a,b,d]

theorem binary_map (f : Signal r→Signal d) (zero : f ∅=∅) (c : Cell r)
    (small : (binary c).isSome=true) : (binary (Tile.liftCell f c)).isSome=true := by
  rw [binary_iff] at small ⊢
  change f c.right=∅ ∨ f c.right=f c.left ∨ f c.left=∅
  rcases small with h|h|h
  · exact Or.inl ((congrArg f h).trans zero)
  · exact Or.inr (Or.inl (congrArg f h))
  · exact Or.inr (Or.inr ((congrArg f h).trans zero))

theorem binary_next (F : Frame r) (all_ : ∀c∈F.original,(binary c).isSome=true) :
    ∀c∈F.next,(binary c).isSome=true := by
  intro c m
  obtain ⟨v,mem,rfl⟩:=List.mem_map.mp m
  apply binary_map _ (project_zero _) _ (all_ _ ?_)
  rcases List.mem_append.mp mem with h|h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem empty_of_binary (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) (enough : cs.length≤fuel)
    (all_ : ∀c∈cs,(binary c).isSome=true) : (build fuel cs t).leaf.1=[] := by
  induction fuel generalizing cs t with
  | zero=>exact List.length_eq_zero_iff.mp (by change cs.length=0; omega)
  | succ fuel ih=>
    cases h : locate cs with
    | none=>
      have no:=(locate_none cs).mp h
      have e : cs=[] := by
        cases cs with
        | nil=>rfl
        | cons c cs=>have a:=all_ c List.mem_cons_self
                     rw [no c List.mem_cons_self] at a
                     contradiction
      subst cs; rfl
    | some F=>
      have shape:=(located _ _ h).1
      have size:=shrinks F
      rw [shape] at size
      have allF : ∀c∈F.original,(binary c).isSome=true := shape ▸ all_
      simpa [build,h,Plan.leaf] using ih F.next (project F.column t) (by omega) (binary_next F allF)

theorem unchanged (cs : List (Cell r)) (t : Signal r) (none_ : ∀c∈cs,binary c=none) :
    prepare cs t=.last cs t := by
  have miss:=(locate_none cs).mpr none_
  unfold prepare
  cases cs.length <;> simp [build,miss]

theorem build_front (fuel : ℕ) (c : Cell r) (a : Choice) (cs : List (Cell r)) (t : Signal r)
    (first : binary c=some a) :
    build (fuel+1) (c::cs) t=.pivot ⟨[],c,a,cs⟩ t
      (build fuel (cs.map (Tile.liftCell (project (c.read a)))) (project (c.read a) t)) := by
  simp [build,locate,first,Frame.next,Frame.live,Frame.column]

@[simp] theorem project_atom (i : Fin r) (s : Signal r) : project {i} s=s.erase i := by
  simp only [project,Finset.singleton_nonempty,dif_pos,Finset.min'_singleton,reduceAt]
  ext j
  by_cases h : i∈s <;> by_cases same : j=i <;> simp_all [Finset.mem_symmDiff,Finset.mem_erase]

end PhysicalPnp.ClauseSyndrome.Quotient
