import PhysicalPnp.IncidenceBag

/-! For existence, a row may be discarded when a reachable row has the same
boundary assignment and hits a superset of its open clauses. Perform this
reduction at every node, including before joins. This changes exact row
membership and can change counts of models. The root decision is preserved. -/

namespace PhysicalPnp.IncidenceBag

def Below (r s : Row v c) : Prop := r.1=s.1 ∧ ∀ i, r.2 i=true → s.2 i=true

instance (r s : Row v c) : Decidable (Below r s) := inferInstanceAs (Decidable (_ ∧ ∀ _, _ → _))

private theorem self (r : Row v c) : Below r r := ⟨rfl,fun _ => id⟩
private theorem through {p q r : Row v c} (l : Below p q) (h : Below q r) : Below p r :=
  ⟨l.1.trans h.1,fun i x => h.2 i (l.2 i x)⟩

def weight (s : Row v c) := (Finset.univ.filter (fun i => s.2 i)).card

def maxima (rows : Finset (Row v c)) : Finset (Row v c) :=
  rows.filter (fun r => ∀ s ∈ rows, Below r s → weight s ≤ weight r)

structure Covers (kept full : Finset (Row v c)) : Prop where
  actual : kept ⊆ full
  enough : ∀ r ∈ full, ∃ s ∈ kept, Below r s

theorem maxima_cover (rows : Finset (Row v c)) : Covers (maxima rows) rows := by
  refine ⟨Finset.filter_subset _ _,fun r hr => ?_⟩
  let candidates := rows.filter (Below r)
  have member : r ∈ candidates := Finset.mem_filter.mpr ⟨hr,self r⟩
  obtain ⟨s,hs,best⟩ := candidates.exists_max_image weight ⟨r,member⟩
  obtain ⟨inRows,larger⟩ := Finset.mem_filter.mp hs
  exact ⟨s,Finset.mem_filter.mpr ⟨inRows,fun t ht extends_ =>
    best t (Finset.mem_filter.mpr ⟨ht,through larger extends_⟩)⟩,larger⟩

theorem maxima_rigid (rows : Finset (Row v c)) {r s : Row v c}
    (hr : r ∈ maxima rows) (hs : s ∈ maxima rows) (more : Below r s) : r=s := by
  let hits (p : Row v c) := Finset.univ.filter (fun i => p.2 i=true)
  have sub : hits r ⊆ hits s := fun _ h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,more.2 _ (Finset.mem_filter.mp h).2⟩
  have eq : hits r=hits s := Finset.eq_of_subset_of_card_le sub
    ((Finset.mem_filter.mp hr).2 s (Finset.mem_filter.mp hs).1 more)
  refine Prod.ext more.1 (funext (fun i => Bool.eq_iff_iff.mpr ?_))
  simpa [hits] using Finset.ext_iff.mp eq i

private theorem compose {p q r : Finset (Row v c)} (a : Covers p q) (b : Covers q r) : Covers p r := by
  refine ⟨fun _ h => b.actual (a.actual h),fun x hx => ?_⟩
  obtain ⟨y,hy,xy⟩ := b.enough x hx
  obtain ⟨z,hz,yz⟩ := a.enough y hy
  exact ⟨z,hz,through xy yz⟩

private theorem map_rows {p q : Finset (Row v c)} (h : Covers p q) (f : Row v c → Row n m)
    (mono : ∀ a b, Below a b → Below (f a) (f b)) : Covers (p.image f) (q.image f) := by
  refine ⟨Finset.image_subset_image h.actual,?_⟩
  intro x hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s,hs,more⟩ := h.enough r hr
  exact ⟨_,Finset.mem_image.mpr ⟨s,hs,rfl⟩,mono r s more⟩

private theorem filtered {p q : Finset (Row v c)} (h : Covers p q)
    (f : Row v c → Bool) (up : ∀ a b, Below a b → f a=true → f b=true) :
    Covers (p.filter (fun r => f r = true)) (q.filter (fun r => f r = true)) := by
  refine ⟨fun _ hx => Finset.mem_filter.mpr ⟨h.actual (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩,?_⟩
  intro x hx
  obtain ⟨hr,yes⟩ := Finset.mem_filter.mp hx
  obtain ⟨s,hs,more⟩ := h.enough x hr
  exact ⟨s,Finset.mem_filter.mpr ⟨hs,up x s more yes⟩,more⟩

def addValues (xs : Finset (Row v c)) : Finset (Row (v+1) c) :=
  ((Finset.univ : Finset Bool) ×ˢ xs).image (fun (b,r) => (consBit b r.1,r.2))

private theorem add_cover {p q : Finset (Row v c)} (h : Covers p q) : Covers (addValues p) (addValues q) := by
  constructor
  · exact Finset.image_subset_image (Finset.product_subset_product_right h.actual)
  · intro x hx
    obtain ⟨⟨b,r⟩,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,more⟩ := h.enough r (Finset.mem_product.mp hr).2
    exact ⟨(consBit b s.1,s.2),Finset.mem_image.mpr ⟨(b,s),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,hs⟩,rfl⟩,congrArg (consBit b) more.1,more.2⟩

def compatible (xs ys : Finset (Row v c)) : Finset (Row v c) :=
  ((xs ×ˢ ys).filter (fun (p,q) => p.1=q.1)).image (fun (p,q) => (p.1,mergeBits p.2 q.2))

private theorem join_cover {p q l r : Finset (Row v c)} (a : Covers p q) (b : Covers l r) :
    Covers (compatible p l) (compatible q r) := by
  constructor
  · exact Finset.image_subset_image (Finset.filter_subset_filter _
      (Finset.product_subset_product a.actual b.actual))
  · intro x hx
    obtain ⟨⟨u,v⟩,ok,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨pair,same⟩ := Finset.mem_filter.mp ok
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp pair
    obtain ⟨u',newU,moreU⟩ := a.enough u hu
    obtain ⟨v',newV,moreV⟩ := b.enough v hv
    have same' : u'.1=v'.1 := moreU.1.symm.trans (same.trans moreV.1)
    refine ⟨(u'.1,mergeBits u'.2 v'.2),Finset.mem_image.mpr ⟨(u',v'),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨newU,newV⟩,same'⟩,rfl⟩,moreU.1,fun i hit => ?_⟩
    change (u.2 i || v.2 i) = true at hit
    change (u'.2 i || v'.2 i) = true
    simp only [Bool.or_eq_true] at hit ⊢
    exact hit.imp (moreU.2 i) (moreV.2 i)

/-- Rebuild only from already pruned children. -/
def Tree.pruned : Tree v c → Finset (Row v c)
  | .leaf => {(nilBits,nilBits)}
  | .newVar t => maxima (addValues t.pruned)
  | .newClause t => maxima (t.pruned.image (fun r => (r.1,consBit false r.2)))
  | .literal i j b t => maxima (t.pruned.image (fun r => (r.1,mark r.2 j (r.1 i == b))))
  | .forgetVar t => maxima (t.pruned.image (fun r => (tailBits r.1,r.2)))
  | .forgetClause t => maxima ((t.pruned.filter (fun r => r.2 0)).image (fun r => (r.1,tailBits r.2)))
  | .join l r => maxima (compatible l.pruned r.pruned)
  | .permute σ τ t => maxima (t.pruned.image (fun r => (r.1 ∘ σ,r.2 ∘ τ)))

theorem pruned_rigid (t : Tree v c) {r s : Row v c} (hr : r ∈ t.pruned) (hs : s ∈ t.pruned)
    (more : Below r s) : r=s := by
  cases t with
  | leaf => exact Subsingleton.elim ..
  | _ => exact maxima_rigid _ hr hs more

theorem pruned_cover (t : Tree v c) : Covers t.pruned t.table := by
  induction t with
  | leaf => exact ⟨fun _ h => h,fun r hr => ⟨r,hr,self r⟩⟩
  | newVar t ih => exact compose (maxima_cover _) (add_cover ih)
  | newClause t ih =>
    apply compose (maxima_cover _) (map_rows ih _ ?_)
    intro p q more
    refine ⟨more.1,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact id
    | succ i => exact more.2 i
  | literal i j b t ih =>
    apply compose (maxima_cover _) (map_rows ih _ ?_)
    intro p q more
    refine ⟨more.1,fun k => ?_⟩
    by_cases eq : k=j
    · subst k
      simp only [mark,Function.update_self,Bool.or_eq_true,more.1]
      exact Or.imp (more.2 j) id
    · simpa [mark,Function.update_of_ne eq] using more.2 k
  | forgetVar t ih =>
    exact compose (maxima_cover _)
      (map_rows ih _ (fun _ _ more => ⟨congrArg tailBits more.1,more.2⟩))
  | forgetClause t ih =>
    exact compose (maxima_cover _)
      (map_rows (filtered ih (fun r => r.2 0) (fun _ _ more => more.2 0)) _
        (fun _ _ more => ⟨more.1,fun i => more.2 i.succ⟩))
  | join l r il ir => exact compose (maxima_cover _) (join_cover il ir)
  | permute σ τ t ih =>
    exact compose (maxima_cover _)
      (map_rows ih _ (fun _ _ more => ⟨congrArg (fun f => f ∘ σ) more.1,fun i => more.2 (τ i)⟩))

theorem root_exact (t : Tree 0 0) : t.pruned = t.table := by
  apply Finset.Subset.antisymm (pruned_cover t).actual
  intro r hr
  obtain ⟨s,hs,_⟩ := (pruned_cover t).enough r hr
  exact (Subsingleton.elim s r) ▸ hs

end PhysicalPnp.IncidenceBag
