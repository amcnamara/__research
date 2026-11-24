import PhysicalPnp.ClauseEvenPadWord
import PhysicalPnp.ClauseRegularPadDegree
import PhysicalPnp.ClauseSparseEliminateStall

/-! An additional affine-plane block makes every signed occurrence count at
least two, including for formerly unused names. On this public SAT encoding
no sparse Davis–Putnam pivot can start, even after names, clauses and literals
are reordered and the parser chooses its own numbering. -/
namespace PhysicalPnp.ClauseRegularPadWord

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear)
open ClauseSparseEliminate (occurrences sweep)
open ClauseEvenPadBarriers (Stalled Mixed)
open ClauseLocalBlocks (Presentation)
open private width base_width from PhysicalPnp.ClauseEvenPadWord
open private records from PhysicalPnp.ClauseLinearWord

private theorem occurs_of_count (F : Formula n) (i : Fin n) (b : Bool) (h : 0<occurrences F i b) :
    ClausePureRepair.occurs F i b=true := by
  induction F with
  | nil=>simp [occurrences,ClauseSparseEliminate.charge] at h
  | cons c F ih=>
    by_cases yes : c.contains (i,b)
    · exact (ClausePureRepair.occurs_iff ..).mpr ⟨c,List.mem_cons_self,List.contains_iff_mem.mp yes⟩
    · change 0<0+ClauseSparseEliminate.rowCost _ c+occurrences F i b at h
      have z : ClauseSparseEliminate.rowCost (ClauseSparseEliminate.weight (i,b)) c=0 := by
        have absent : (i,b)∉c := fun mem=>yes (List.contains_iff_mem.mpr mem)
        have zero : c.map (ClauseSparseEliminate.weight (i,b))=c.map (fun _=>0) := by
          apply List.map_congr_left
          intro lit hl
          have diff : lit≠(i,b) := fun eq=>absent (eq ▸ hl)
          simp [ClauseSparseEliminate.weight,diff]
        simp [ClauseSparseEliminate.rowCost,zero,List.map_const']
      have tail := ih (by omega)
      exact (ClausePureRepair.occurs_iff ..).mpr (by
        obtain ⟨d,hd,hl⟩ := (ClausePureRepair.occurs_iff ..).mp tail
        exact ⟨d,List.mem_cons_of_mem _ hd,hl⟩)

def diagram (w : Word) := ClauseRegularPad.formula (ClauseEvenPadWord.diagram w)
def file (w : Word) := HistoryCNF.serialize (diagram w)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,diagram,ClauseRegularPad.model_iff,←HistoryCNF.serialize_sat_iff]
  exact ClauseEvenPadWord.equivalent w

theorem shape (w : Word) : Proper (diagram w) ∧ Linear (diagram w) :=
  ClauseRegularPad.proper_linear _ (ClauseEvenPadWord.proper w) (ClauseEvenPadWord.linear w)

private theorem full (F : Formula n) : ClauseOccurrenceQuotient.Full (ClauseRegularPad.formula F) := by
  intro i
  obtain ⟨c,inF,_,_,_,hc,_⟩ := ClauseRegularPad.two_rows F i true
  exact ⟨c,inF,List.mem_map_of_mem (f:=Prod.fst) hc⟩

/-- The four preprocessing fixed points and the two clamp reports refer to
the file once parsed. The sweep schedule may be chosen freely. -/
def Blind (w : Word) := ∃p,SpectralRawFormula.parse w=some p ∧ Stalled p.formula ∧
  (∀us,ClauseSparseEliminate.sweep us p.formula=⟨p.formula,[]⟩) ∧
  ClauseLinearProbe.rawRefutes w=some false ∧ ClauseLinearTwoProbe.raw w=some false

theorem presented (F : Formula n) (sh : Proper F ∧ Linear F) (even : ∀i,Even (ClauseLinearFold.degree F i))
    (e : Fin (ClauseRegularPad.sites n)≃Fin m) (G : Formula m) (view : Presentation e (ClauseRegularPad.formula F) G)
    (f : Fin m ↪ ℕ) (w : Word) (spelled : HistoryCNF.parse w=some (G.relabel f)) : Blind w := by
  let A := ClauseRegularPad.formula F
  let p := SpectralRawFormula.pack (G.relabel f)
  obtain ⟨d,h⟩ := ClauseOccurrenceQuotient.packed_as_presentation e _ G view (full F) f
  have ps := (ClauseLinearProbe.shape_presented d A p.formula h).mpr (ClauseRegularPad.proper_linear _ sh.1 sh.2)
  have many (j : Fin p.names.length) (b : Bool) : 2≤occurrences p.formula j b := by
    obtain ⟨i,rfl⟩ := d.surjective j
    rw [ClauseSparseEliminate.presented_occurrences d A p.formula h]
    exact ClauseRegularPad.each_sign F i b
  have mi : Mixed p.formula := fun j=>(occurs_of_count _ j false (by have := many j false; omega)).trans
    (occurs_of_count _ j true (by have := many j true; omega)).symm
  have ev (j : Fin p.names.length) : Even (ClauseLinearFold.degree p.formula j) := by
    obtain ⟨i,rfl⟩ := d.surjective j
    rw [ClauseLinearFold.degree_presented d A p.formula h]
    exact ClauseRegularPad.even_degree F even i
  have parser : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,spelled,p]
  exact ⟨p,parser,ClauseEvenPadBarriers.unchanged _ ps.1 ps.2 mi ev,
    ClauseSparseEliminate.sweep_unchanged _ ps.1 many,
    ClauseLinearProbe.packed_false _ _ parser ps.1 ps.2,
    ClauseLinearTwoProbe.packed_clear _ _ parser ps.1 ps.2⟩

theorem observed (w : Word) : Blind (file w) :=
  presented _ ⟨ClauseEvenPadWord.proper w,ClauseEvenPadWord.linear w⟩
    (ClauseEvenPad.even_degree _) (Equiv.refl _) (diagram w)
    ⟨diagram w,by change ((diagram w).relabel id).Perm (diagram w); simp, List.forall₂_same.mpr (by simp)⟩
    Fin.valEmbedding _ (HistoryCNF.parse_serialize _)

theorem quadratic (w : Word) : (file w).length≤400000000000*(w.length+1)^2 := by
  let F := ClauseLinearWord.diagram w
  let A := ClauseEvenPad.formula F
  have cnt := ClauseEvenPad.resources F
  have wid : width A=22*ClauseLinearWord.sites w.length :=
    cnt.1.trans (congrArg (22*·) (base_width w))
  have rows : A.length≤ClauseLinearWord.clauses w.length+15*ClauseLinearWord.sites w.length :=
    cnt.2.trans_eq (congrArg₂ (·+·) (ClauseLinearWord.size w) (congrArg (15*·) (base_width w)))
  have raw := ClauseRegularPad.serialized_bits A
  change (file w).length≤1+(2*(width A*9).size+3)*(LocalCNF.records A+48*width A) at raw
  rw [records A (ClauseEvenPadWord.proper w),wid] at raw
  have addr (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  apply raw.trans
  apply Nat.le_trans (by gcongr; apply addr : _≤1+(2*(22*ClauseLinearWord.sites w.length*9)+3)*
    (4*(ClauseLinearWord.clauses w.length+15*ClauseLinearWord.sites w.length)+48*(22*ClauseLinearWord.sites w.length)))
  simp only [ClauseLinearWord.sites,ClauseLinearWord.inputClauses,ClauseLinearWord.clauses,
    ClauseAffineBlindSource.tripleCount,ClauseAffineBlindSource.variableCount,ClauseParityFixedInput.spinCount,
    ClauseParityFixedInput.clauses]
  ring_nf
  omega

end PhysicalPnp.ClauseRegularPadWord
