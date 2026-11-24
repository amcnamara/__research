import PhysicalPnp.TourSwitchParseCovers
import PhysicalPnp.TourSwitchWord

/-! Simultaneous arbitrary relabeling of both matrix axes preserves shape,
degree and all covers. The parser may choose a different base on a new
spelling; its recovered covers correspond by conjugation. -/
namespace PhysicalPnp.TourSwitchParse

def rename (e : Perm n) (A : Matrix n) : Matrix n := fun i j=>A (e.symm i) (e.symm j)

private theorem two_ports (p : Fin n→Bool) (a b : Fin n) (distinct : a≠b)
    (edges : ∀i,p i=true ↔ i=a ∨ i=b) : (neighbors p).length=2 := by
  have eq : (neighbors p).toFinset={a,b} := by ext j; simp [edges]
  rw [← List.toFinset_card_of_nodup (neighbors_nodup p),eq]
  simp [distinct]

theorem regular_rename (e : Perm n) (A : Matrix n) (h : Regular A) : Regular (rename e A) := by
  let P := (census A).ports
  have ok : Incidence A P := incidence A h
  refine ⟨h.positive,fun i=>h.diagonal _,fun i=>?_,fun j=>?_⟩
  · apply two_ports _ (e (P.row (e.symm i)).1) (e (P.row (e.symm i)).2) (e.injective.ne (ok.row_ne _))
    intro j
    simp only [rename,ok.row_mem,e.symm_apply_eq]
  · apply two_ports _ (e (P.col (e.symm j)).1) (e (P.col (e.symm j)).2) (e.injective.ne (ok.col_ne _))
    intro i
    simp only [rename,ok.col_mem,e.symm_apply_eq]

theorem cover_rename (e : Perm n) (A : Matrix n) (p : Perm n) :
    Cover (rename e A) (e.permCongr p) ↔ Cover A p := by
  constructor
  · intro h i
    simpa [rename,Equiv.permCongr_apply] using h (e i)
  · intro h i
    simpa [rename,Equiv.permCongr_apply] using h (e.symm i)

theorem parse_renamed (e : Perm n) (A : Matrix n) (h : Regular A) :
    ∃B,parse n (TourSwitchWord.encode (rename e A))=some B ∧ ∀p : Perm n,
      Cover A p ↔ ∃ (big : List (Perm n)) (little : List (Fin n×Fin n)),
        big.Sublist B.large ∧ little.Sublist B.small ∧
        e.permCongr p=(B.base*big.prod)*(little.map swapPair).prod := by
  have accepted := (parse_isSome n (TourSwitchWord.encode (rename e A))).mpr
    ⟨TourSwitchWord.encode_length _,by simpa using regular_rename e A h⟩
  obtain ⟨B,found⟩ := Option.isSome_iff_exists.mp accepted
  have spec := parse_spec _ _ B found
  rw [TourSwitchWord.matrix_encode] at spec
  exact ⟨B,found,fun p=>(cover_rename e A p).symm.trans (cover_iff_subproducts spec _)⟩

end PhysicalPnp.TourSwitchParse
