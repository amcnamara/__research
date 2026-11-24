import PhysicalPnp.ClauseLinearFoldCompiler
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ClauseLinearWord

/-! A public renaming, reordering the clauses, permuting the literal slots,
and the dense numbering chosen by the raw SAT parser all preserve detection. -/
namespace PhysicalPnp.ClauseLinearFold

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (Presentation)
open ClauseOccurrenceCycle (Source)
open private rowPartner from PhysicalPnp.ClauseOccurrenceQuotientPacking

def rename (f : Fin n↪Fin m) (p : Pattern n) : Pattern m :=
  ⟨fun j=>(f (p.external j).1,(p.external j).2),f∘p.hidden⟩

private theorem row_test {c d : Clause n} : sameRow c d=true ↔ c.length=3 ∧ d.length=3 ∧ c.Perm d := by
  simp only [sameRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

private theorem relabel_row {c d : Clause n} (f : Fin n↪Fin m) (hit : sameRow c d=true) :
    sameRow (c.relabel f) (d.relabel f)=true := by
  obtain ⟨l,r,perm⟩ := row_test.mp hit
  exact row_test.mpr ⟨(List.length_map ..).trans l,(List.length_map ..).trans r,perm.map _⟩

private theorem touches_map (p : Pattern n) (f : Fin n↪Fin m) (c : Clause n) :
    touches (rename f p) (c.relabel f)=touches p c := by
  apply Bool.eq_iff_iff.mpr
  rw [touches_iff,touches_iff]
  constructor
  · rintro ⟨l,hl,j,eq⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ⟨a,ha,j,f.injective eq⟩
  · rintro ⟨l,hl,j,eq⟩
    exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,j,congrArg f eq⟩

private theorem inside_map (p : Pattern n) (f : Fin n↪Fin m) (F : Formula n) :
    inside (rename f p) (F.relabel f)=(inside p F).relabel f := by
  simp only [inside,CNF.relabel,List.filter_map,Function.comp_def,touches_map]

private theorem rows_map (p : Pattern n) (f : Fin n↪Fin m) : rows (rename f p)=(rows p).relabel f := by
  simp only [rows,CNF.relabel_relabel]
  apply congrArg₂ CNF.relabel
  · funext x; cases x <;> rfl
  · rfl

theorem renamed_check (F : Formula n) (p : Pattern n) (f : Fin n↪Fin m) (ok : check F p=true) :
    check (F.relabel f) (rename f p)=true := by
  obtain ⟨formed,count,expected,actual⟩ := (check_iff ..).mp ok
  rw [check_iff,inside_map,rows_map]
  refine ⟨⟨fun i j eq=>formed.1 i j (f.injective eq),fun i j eq=>formed.2 i j (f.injective eq)⟩,
    (List.length_map ..).trans count,?_,?_⟩
  · rintro _ mc
    obtain ⟨c,original,rfl⟩ := List.mem_map.mp mc
    obtain ⟨d,md,hit⟩ := expected c original
    exact ⟨_,List.mem_map.mpr ⟨d,md,rfl⟩,relabel_row f hit⟩
  · rintro _ md
    obtain ⟨d,original,rfl⟩ := List.mem_map.mp md
    obtain ⟨c,mc,hit⟩ := actual d original
    exact ⟨_,List.mem_map.mpr ⟨c,mc,rfl⟩,relabel_row f hit⟩

private theorem outer {F G : Formula n} (p : Pattern n) (perm : F.Perm G) (ok : check F p=true) : check G p=true := by
  obtain ⟨form,count,ex,act⟩ := (check_iff ..).mp ok
  have near : (inside p F).Perm (inside p G) := perm.filter _
  apply (check_iff ..).mpr
  refine ⟨form,near.length_eq.symm.trans count,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,hit⟩ := ex c hc
    exact ⟨d,near.mem_iff.mp hd,hit⟩
  · exact fun d hd=>act d (near.mem_iff.mpr hd)

private theorem touches_perm {c d : Clause n} (p : Pattern n) (perm : c.Perm d) : touches p c=touches p d := by
  apply Bool.eq_iff_iff.mpr
  rw [touches_iff,touches_iff]
  exact ⟨fun ⟨l,hl,j,h⟩=>⟨l,perm.mem_iff.mp hl,j,h⟩,fun ⟨l,hl,j,h⟩=>⟨l,perm.mem_iff.mpr hl,j,h⟩⟩

private theorem inside_perm {F G : Formula n} (p : Pattern n) (pairs : List.Forall₂ List.Perm F G) :
    List.Forall₂ List.Perm (inside p F) (inside p G) := by
  induction pairs with
  | nil => exact .nil
  | @cons c d F G perm _ ih =>
    cases h : touches p d <;> simp only [inside,List.filter_cons,touches_perm p perm,h,Bool.false_eq_true,if_false,if_true] at ih ⊢
    · exact ih
    · exact .cons perm ih

private theorem inner {F G : Formula n} (p : Pattern n) (pairs : List.Forall₂ List.Perm F G) (ok : check F p=true) :
    check G p=true := by
  obtain ⟨form,count,ex,act⟩ := (check_iff ..).mp ok
  have near := inside_perm p pairs
  apply (check_iff ..).mpr
  refine ⟨form,near.length_eq.symm.trans count,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,hit⟩ := ex c hc
    obtain ⟨v,hv,perm⟩ := rowPartner near hd
    obtain ⟨l,r,old⟩ := row_test.mp hit
    exact ⟨v,hv,row_test.mpr ⟨l,perm.length_eq.symm.trans r,old.trans perm⟩⟩
  · intro v hv
    have rev : List.Forall₂ List.Perm (inside p G) (inside p F) := near.flip.imp (fun _ _ q=>q.symm)
    obtain ⟨d,hd,perm⟩ := rowPartner rev hv
    obtain ⟨c,hc,hit⟩ := act d hd
    obtain ⟨l,r,old⟩ := row_test.mp hit
    exact ⟨c,hc,row_test.mpr ⟨perm.length_eq.trans l,r,perm.trans old⟩⟩

theorem presented_check (F : Formula n) (p : Pattern n) (e : Fin n≃Fin m) (G : Formula m)
    (view : Presentation e F G) (ok : check F p=true) : check G (rename e.toEmbedding p)=true := by
  obtain ⟨H,order,pairs⟩ := view
  exact inner _ pairs (outer _ order (renamed_check _ _ _ ok))

theorem raw_compiled (A : Source n m) (k : Fin m) (allNames : ClauseOccurrenceQuotient.Full (ClauseLinearCover.formula A))
    (e : Fin (n+m*4)≃Fin d) (G : Formula d) (view : Presentation e (ClauseLinearCover.formula A) G)
    (f : Fin d↪ℕ) (w : Word) (parsed : HistoryCNF.parse w=some (G.relabel f)) :
    ∃input : SpectralRawFormula.Packed,SpectralRawFormula.parse w=some input ∧ (discover input.formula).isSome=true := by
  obtain ⟨q,pres⟩ := ClauseOccurrenceQuotient.packed_as_presentation e _ G view allNames f
  refine ⟨_,by simp [SpectralRawFormula.parse,parsed],complete _ _ (presented_check _ _ q _ pres (compiled_check A k))⟩

private theorem full_cube (yes : Bool) : ClauseOccurrenceQuotient.Full (ClauseLinearWord.cube yes) := by
  have covered : ∀b (i : Fin 35),(ClauseLinearWord.cube b).any (fun c=>c.any (fun l=>l.1==i))=true := by decide +kernel
  intro i
  obtain ⟨c,hc,found⟩ := List.any_eq_true.mp (covered yes i)
  obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp found
  exact ⟨c,hc,List.mem_map.mpr ⟨l,hl,beq_iff_eq.mp eq⟩⟩

theorem matched_raw (yes : Bool) : ∃input : SpectralRawFormula.Packed,
    SpectralRawFormula.parse (ClauseLinearWord.cubeFile yes)=some input ∧ (discover input.formula).isSome=true := by
  let F := ClauseLinearWord.cube yes
  have pairs : List.Forall₂ List.Perm F F := by
    induction F with
    | nil => exact .nil
    | cons c cs ih => exact .cons (.refl c) ih
  have view : Presentation (Equiv.refl _) F F := ⟨F,by change (F.relabel id).Perm F; simp,pairs⟩
  exact raw_compiled (ClauseLinearWord.cubeSource yes) 0 (full_cube yes) (Equiv.refl _) F view
    Fin.valEmbedding _ (HistoryCNF.parse_serialize _)

end PhysicalPnp.ClauseLinearFold
