import PhysicalPnp.WiringCrossedReadout

/-! An ordinary path decomposition of the same full junction incidence
graph. It covers all data, auxiliary sites and original ternary junctions,
including the wrap-around edge. Every bag has at most 86 vertices. -/
namespace PhysicalPnp.WiringCrossed.Bags

open SharingCircle

abbrev SiteIndex (k : ℕ) := Fin k × Fin 12 × Fin 4
abbrev RowIndex (k : ℕ) := Fin k × Fin 12 × Fin 3
abbrev Vertex (k : ℕ) := SiteIndex k ⊕ RowIndex k
abbrev Within := (Fin 12 × Fin 4) ⊕ (Fin 12 × Fin 3)

def blockSite (j : Fin k) : Within → Vertex k
  | .inl u=>.inl (j,u)
  | .inr u=>.inr (j,u)

def first (j : Fin k) : Fin k := ⟨0,by have h:=j.isLt;omega⟩

def entry (j : Fin k) : Vertex k := .inl (j,0,0)

def bag (j : Fin k) : Finset (Vertex k) :=
  insert (entry (first j)) (insert (entry (rot k j)) (Finset.univ.image (blockSite j)))

theorem size (j : Fin k) : (bag j).card ≤ 86 := by
  have images : (Finset.univ.image (blockSite j)).card ≤ 84 :=
    (Finset.card_image_le).trans_eq (by decide)
  have twice := Finset.card_insert_le (entry (first j))
    (insert (entry (rot k j)) (Finset.univ.image (blockSite j)))
  have once := Finset.card_insert_le (entry (rot k j)) (Finset.univ.image (blockSite j))
  unfold bag
  omega

theorem own (j : Fin k) (s : Within) : blockSite j s∈bag j := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩

theorem covers (v : Vertex k) : ∃j,v∈bag j := by
  rcases v with ⟨j,u⟩|⟨j,u⟩
  · exact ⟨j,own j (.inl u)⟩
  · exact ⟨j,own j (.inr u)⟩

private theorem variable_mem (a j : Fin k) (s : Fin 12) (p : Fin 4) :
    (Sum.inl (a,s,p) : Vertex k)∈bag j ↔
      a=j ∨ (s=0 ∧ p=0 ∧ (a.val=0 ∨ a=rot k j)) := by
  simp only [bag,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,entry,Sum.inl.injEq,
    Prod.mk.injEq]
  constructor
  · intro h
    rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨u,e⟩
    · exact Or.inr ⟨rfl,rfl,Or.inl (congrArg Fin.val e)⟩
    · exact Or.inr ⟨rfl,rfl,Or.inr e⟩
    · cases u with
      | inl u=>exact Or.inl (congrArg Prod.fst (Sum.inl.inj e)).symm
      | inr u=>cases e
  · rintro (rfl|⟨rfl,rfl,zero|next⟩)
    · exact Or.inr (Or.inr ⟨.inl _,rfl⟩)
    · exact Or.inl ⟨Fin.ext zero,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨next,rfl,rfl⟩)

private theorem row_mem (a j : Fin k) (u : Fin 12 × Fin 3) :
    (Sum.inr (a,u) : Vertex k)∈bag j ↔ a=j := by
  constructor
  · intro mem
    obtain ⟨v,_,e⟩ : ∃ v∈(Finset.univ : Finset Within),blockSite j v=.inr (a,u) := by
      simpa [bag,entry] using mem
    cases v with
    | inl v=>cases e
    | inr v=>exact (congrArg Prod.fst (Sum.inr.inj e)).symm
  · intro eq; subst a; exact own j (.inr u)

/-- The occurrences of each individual graph vertex form a contiguous
interval of bag indices along the ordinary (nonperiodic) path. -/
theorem interval (v : Vertex k) (left mid right : Fin k) (le1 : left≤mid) (le2 : mid≤right)
    (a : v∈bag left) (b : v∈bag right) : v∈bag mid := by
  rcases v with ⟨j,s,p⟩|⟨j,u⟩
  · rw [variable_mem] at a b ⊢
    by_cases atEntry : s=0 ∧ p=0
    · obtain ⟨rfl,rfl⟩:=atEntry
      simp only [true_and] at a b ⊢
      by_cases zero : j.val=0
      · exact Or.inr (Or.inl zero)
      · have near (q : Fin k) (h : j=q ∨ j.val=0 ∨ j=rot k q) :
            j.val=q.val ∨ j.val=q.val+1 := by
          rcases h with rfl|bad|eq
          · exact Or.inl rfl
          · contradiction
          · have pos:=congrArg Fin.val eq
            rw [rotate_value] at pos; split at pos <;> omega
        have lo:=near left a
        have hi:=near right b
        have bounds : left.val≤mid.val ∧ mid.val≤right.val := ⟨le1,le2⟩
        by_cases same : j=mid
        · exact Or.inl same
        · have ne : j.val≠mid.val := fun h=>same (Fin.ext h)
          right;right;apply Fin.ext
          rw [rotate_value];split <;> omega
    · have lj : j=left := a.elim id (fun h=>False.elim (atEntry ⟨h.1,h.2.1⟩))
      have rj : j=right := b.elim id (fun h=>False.elim (atEntry ⟨h.1,h.2.1⟩))
      exact Or.inl (le_antisymm (lj▸le1) (rj▸le2))
  · rw [row_mem] at a b ⊢
    exact le_antisymm (a▸le1) (b▸le2)

def indexSite (u : Site (12*k)) : Vertex k :=
  let t:=(addresses k).symm u.1
  .inl (t.1,t.2,u.2)

@[simp] theorem index_pos (j : Fin k) (s : Fin 12) (p : Fin 4) :
    indexSite (pos j s,p)=.inl (j,s,p) := by
  change Sum.inl (((addresses k).symm ((addresses k) (j,s))).1,
    ((addresses k).symm ((addresses k) (j,s))).2,p)=_
  simp

theorem incidence (ps : Program k) (j : Fin k) (s : Fin 12) (m : Fin 3)
    (u : Site (12*k)) (touch : u∈(triple (rot _) (wires ps) (pos j s,m)).sites) :
    indexSite u∈bag j ∧ (Sum.inr (j,s,m) : Vertex k)∈bag j := by
  refine ⟨?_,own j (.inr (s,m))⟩
  have here (q : Fin 12) (p : Fin 4) : indexSite (pos j q,p)∈bag j :=
    (index_pos j q p) ▸ own j (.inl (q,p))
  have next : indexSite (rot _ (pos j s),0)∈bag j := by
    rw [turn];split
    · rw [index_pos,variable_mem];tauto
    · exact here _ _
  fin_cases m <;> simp [triple,Triple.sites,data,copy,SharingCircle.left,SharingCircle.right,wire_at] at touch <;>
    rcases touch with rfl|rfl|rfl <;> first | exact next | exact here _ _

end PhysicalPnp.WiringCrossed.Bags
