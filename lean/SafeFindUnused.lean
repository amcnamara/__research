import SafeFindFirstEdge

namespace SafeFind.Longest

variable {n : ℕ} {h : History} {e : Edge} {p : Pattern}
def Negative (h : History) := ∀ a∈h, a.2=(true,true)
def sparse (e : Edge) (p : Pattern) (i : ℕ) :=
  if i=e.1 then p.1 else if i=e.2 then p.2 else false

theorem untouched (previous : Negative h) (valid : Valid n e) (legal : Legal n h)
    (notSeen : e∉h.map Prod.fst) : Full n h e := by
  refine ⟨valid,fun v => ⟨(List.range n).map (sparse e v),?_⟩⟩
  have atBit (i : ℕ) (hi : i<n) :
      bit ((List.range n).map (sparse e v)) i=sparse e v i := by
    simp [bit,List.getD_eq_getElem?_getD,List.getElem?_range hi]
  have choices (i : ℕ) (a : sparse e v i=true) : i=e.1 ∨ i=e.2 := by
    unfold sparse at a
    split at a
    · exact Or.inl (by assumption)
    split at a
    · exact Or.inr (by assumption)
    contradiction
  have smaller := valid.1
  have large := valid.2
  refine ⟨⟨by simp,?_⟩,?_⟩
  · intro a ha equality
    have ok := legal.1 _ ha
    have order := ok.1
    rw [observe,atBit _ (order.trans ok.2),atBit _ ok.2,previous _ ha,Prod.mk.injEq] at equality
    have left := choices _ equality.1
    have right := choices _ equality.2
    exact notSeen (List.mem_map.mpr ⟨a,ha,Prod.ext (by omega) (by omega)⟩)
  · rw [observe,atBit _ (smaller.trans large),atBit _ large]
    simp [sparse,smaller.ne']

theorem available (n : ℕ) (e : Edge) (g : Graph) (use : e ∈ g) (r : Valid n e) :
    e∈eligible n 0 g := by
  let a := (List.range n).filter (fun i => i==e.1 || i==e.2)
  have l : e.1∈a := by simp [a,r.1.trans r.2]
  have b : e.2∈a := by simp [a,r.2]
  refine (eligible_iff ..).mpr ⟨use,a,List.filter_sublist ..,?_,l,b⟩
  intro i hi
  have choice : i=e.1 ∨ i=e.2 := by simpa using (List.mem_filter.mp hi).2
  apply List.length_pos_iff.mpr
  rcases choice with rfl|rfl
  · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨b,(linked_iff ..).mpr (.inl use)⟩)
  · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨l,(linked_iff ..).mpr (.inr use)⟩)

theorem not_seen (lt : h.length < n.choose 2) :
    ∃ e, Valid n e ∧ e∉h.map Prod.fst := by
  by_contra! many
  have sub : (edges n).toFinset ⊆ (h.map Prod.fst).toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (many e ((mem_edges n e).mp (List.mem_toFinset.mp he)))
  have bad := (Finset.card_le_card sub).trans (List.toFinset_card_le ..)
  rw [List.toFinset_card_of_nodup (fresh_edges _),number_edges,List.length_map] at bad
  omega

theorem no_short (legal : Legal n h) : short 1 (report n 1 h)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨full,all⟩ := complete_short (by decide) legal.1 hb
  obtain ⟨x,hx⟩ := full.2 b.1.2
  obtain ⟨_,_,_,_,len⟩ := (short_iff ..).mp hb
  have := List.length_pos_of_mem ((all _).mpr hx)
  omega

theorem nonempty (previous : Negative h) (legal : Legal n h) (lt : h.length<n.choose 2) :
    report n 1 h ≠ [] := by
  obtain ⟨e,he,unused⟩ := not_seen lt
  have mem := (column_iff (by decide : 0<1) legal.1 e).mpr (untouched previous he legal unused)
  intro zero
  simp [zero,columns] at mem

#print axioms untouched
end SafeFind.Longest
