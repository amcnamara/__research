import PhysicalPnp.ClauseLinearCover
import PhysicalPnp.ClauseLinearProbe

/-! Inside one copy of the six-clause F₆ forcer, the ordered rows meet in
at most one name. Between different source clauses the auxiliary sites are
disjoint and each emitted clause has just one external site. The finite
pattern is from section 6 of Dominik Scheder, *Unsatisfiable Linear k-CNFs
Exist, for every k* (2007), https://arxiv.org/pdf/0708.2336#page=10. -/
namespace PhysicalPnp.ClauseLinearCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle (Source ThreeSlots source)
open ClauseLinearProbe (Linear Proper OverlapOne names)
open ClauseLinearForcer (port first second)

private def atMostOne (xs ys : List α) := ∀i∈xs,i∈ys → ∀j∈xs,j∈ys → j=i

private theorem native :
    ∀(s : Fin 3→Bool) (i j : Fin 6),i≠j →
      atMostOne ((ClauseLinearForcer.row s i).map Prod.fst) ((ClauseLinearForcer.row s j).map Prod.fst) := by
  let ns (r : Fin 6) := ((ClauseLinearForcer.row (fun _=>false) r).map Prod.fst).toFinset
  have counted : ∀i j : Fin 6,i≠j → (ns i ∩ ns j).card≤1 := by unfold ns; decide +kernel
  intro s i j different u ui uj v vi vj
  exact Finset.card_le_one.mp (counted i j different) v
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr vi,List.mem_toFinset.mpr vj⟩) u
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ui,List.mem_toFinset.mpr uj⟩)

private theorem under_embedding (f : α→β) (inj : Function.Injective f) (xs ys : List α)
    (alone : atMostOne xs ys) : atMostOne (xs.map f) (ys.map f) := by
  intro i ix iy j jx jy
  obtain ⟨a,xa,rfl⟩ := List.mem_map.mp ix
  obtain ⟨b,xb,rfl⟩ := List.mem_map.mp jx
  obtain ⟨a',ya,fa⟩ := List.mem_map.mp iy
  obtain ⟨b',yb,fb⟩ := List.mem_map.mp jy
  exact congrArg f (alone a xa (inj fa ▸ ya) b xb (inj fb ▸ yb))

private theorem map_injective (A : Source n m) (k : Fin m)
    (distinct : Function.Injective (fun t=>(A k t).1)) : Function.Injective (mapSite A k) := by
  rintro (u|u) (v|v) eq
  · exact congrArg Sum.inl (distinct (Sum.inl.inj ((index n m).injective eq)))
  · have bad : (Sum.inl (A k u).1 : Fin n ⊕ (Fin m × Fin 4))=.inr (k,v) := (index n m).injective eq
    cases bad
  · have bad : (Sum.inr (k,u) : Fin n ⊕ (Fin m × Fin 4))=.inl (A k v).1 := (index n m).injective eq
    cases bad
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj ((index n m).injective eq)))

private theorem mapped_names (c : CNF.Clause α) (f : α→β) :
    (c.relabel f).map Prod.fst=(c.map Prod.fst).map f := by
  simp [CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem within (A : Source n m) (k : Fin m) (i j : Fin 6) (ne : i≠j)
    (distinct : Function.Injective (fun t=>(A k t).1)) :
    OverlapOne (mount A k i) (mount A k j) := by
  change atMostOne ((mount A k i).map Prod.fst) ((mount A k j).map Prod.fst)
  simp only [mount,mapped_names]
  exact under_embedding _ (map_injective A k distinct) _ _ (native _ i j ne)

private theorem external_ne_aux (m : ℕ) (i : Fin n) (k : Fin m) (p : Fin 4) : data m i≠aux n k p := by
  intro eq
  have bad : (Sum.inl i : Fin n ⊕ (Fin m × Fin 4))=.inr (k,p) := (index n m).injective eq
  cases bad

private theorem private_groups (k l : Fin m) (ne : k≠l) (u v : Fin 4) :
    aux n k u≠aux n l v := fun eq=>ne (congrArg Prod.fst (Sum.inr.inj ((index n m).injective eq)))

private theorem in_row (A : Source n m) (k : Fin m) (j : Fin 6) (x : Fin (n+m*4))
    (mem : x∈names (mount A k j)) :
    x=data m (A k (port j)).1 ∨ ∃p : Fin 4,x=aux n k p := by
  change x∈[data m (A k (port j)).1,aux n k (first j).1,aux n k (second j).1] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨_,h⟩
  · exact Or.inr ⟨_,h⟩

private theorem across (A : Source n m) (k l : Fin m) (ne : k≠l) (i j : Fin 6) :
    OverlapOne (mount A k i) (mount A l j) := by
  have external (x : Fin (n+m*4)) (hx : x∈names (mount A k i)) (ix : x∈names (mount A l j)) :
      x=data m (A k (port i)).1 := by
    rcases in_row A k i x hx with dataSite|⟨p,rfl⟩
    · exact dataSite
    rcases in_row A l j _ ix with h|⟨q,h⟩
    · exact (external_ne_aux _ _ k p h.symm).elim
    · exact (private_groups k l ne p q h).elim
  intro x hx ix y hy iy
  exact (external y hy iy).trans (external x hx ix).symm

/-- For each source clause the three external sites must be distinct.
External variables may occur in arbitrarily many other source clauses. -/
theorem formula_linear (A : Source n m) (distinct : ∀k,Function.Injective (fun t=>(A k t).1)) :
    Linear (formula A) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    exact List.pairwise_ofFn.mpr (fun _ _ lt=>within A k _ _ (Fin.ne_of_lt lt) (distinct k))
  · apply (List.nodup_finRange m).imp
    intro k l ne x ix y iy
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp ix
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp iy
    exact across A k l ne p q

/-- Proper output triples also hold for source clauses with repeated names,
as each output row contains just one external variable. -/
theorem formula_proper (A : Source n m) : Proper (formula A) := by
  intro c mem
  obtain ⟨k,_,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp inside
  have two : ∀ j : Fin 6,(first j).1≠(second j).1 := by decide +kernel
  change [data m (A k (port j)).1,aux n k (first j).1,aux n k (second j).1].Nodup ∧ 3=3
  simp [data,aux,two]

private theorem source_distinct (F : Formula n) (slots : ThreeSlots F) (distinct : ∀c∈F,(c.map Prod.fst).Nodup)
    (k : Fin F.length) : Function.Injective (fun t=>(source F slots k t).1) := by
  let c := F.get k
  have ok := distinct c (List.get_mem ..)
  have size := slots c (List.get_mem ..)
  have valid (t : Fin 3) : t.val<(c.map Prod.fst).length := by rw [List.length_map,size]; exact t.isLt
  intro i j equal
  apply Fin.ext
  apply (ok.getElem_inj_iff (hi:=valid i) (hj:=valid j)).mp
  simpa only [List.getElem_map] using equal

theorem encode_linear (F : Formula n) (slots : ThreeSlots F) (distinct : ∀c∈F,(c.map Prod.fst).Nodup) :
    Linear (encode F slots) := formula_linear _ (source_distinct F slots distinct)

theorem encode_proper (F : Formula n) (slots : ThreeSlots F) : Proper (encode F slots) := formula_proper _

end PhysicalPnp.ClauseLinearCover
