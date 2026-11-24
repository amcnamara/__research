import PhysicalPnp.ClauseRegularPadWord
import PhysicalPnp.ClauseBalancedPadReadout

/-! The number displayed by every single-port mean-energy test on this
public encoding depends only on the original file length. The packed file
still represents the full original SAT decision. -/
namespace PhysicalPnp.ClauseBalancedPadWord

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseSparseEliminate (occurrences)
open ClauseProductMean (mean)
open ClauseThermalPort (pinned)
open private width base_width from PhysicalPnp.ClauseEvenPadWord
open private full from PhysicalPnp.ClauseRegularPadWord
open private records from PhysicalPnp.ClauseLinearWord

def diagram (w : Word) := ClauseBalancedPad.regular (ClauseLinearWord.diagram w)
def file (w : Word) := HistoryCNF.serialize (diagram w)
def rows (L : ℕ) := 268*ClauseLinearWord.clauses L+12*ClauseLinearWord.sites L
def sites (L : ℕ) := 9*(ClauseLinearWord.sites L+21*ClauseLinearWord.clauses L)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,diagram,ClauseBalancedPad.regular_model_iff,←HistoryCNF.serialize_sat_iff]
  exact ClauseLinearWord.equivalent w

theorem size (w : Word) : width (diagram w)=sites w.length ∧ (diagram w).length=rows w.length := by
  let F := ClauseLinearWord.diagram w
  obtain ⟨names,len,_⟩ := ClauseBalancedPad.regular_resources F
  have ports := ClauseBalancedPad.proper_width F (ClauseLinearWord.proper w)
  have m : F.length=ClauseLinearWord.clauses w.length := ClauseLinearWord.size w
  have n : width F=ClauseLinearWord.sites w.length := base_width w
  unfold sites rows
  rw [←m,←n]
  constructor
  · rw [show width (diagram w)=9*(width F+7*ClauseBalancedPad.width F) from names,ports]
    ring
  · rw [show (diagram w).length=F.length+12*width F+89*ClauseBalancedPad.width F from len,ports]
    ring

theorem stalled (w : Word) : ClauseRegularPadWord.Blind (file w) := by
  let F := ClauseLinearWord.diagram w
  let A := ClauseBalancedPad.formula F
  have even (i) : Even (ClauseLinearFold.degree A i) := by
    rw [←ClauseSparseEliminate.degree_split,ClauseBalancedPad.balanced]
    exact ⟨_,rfl⟩
  let G := diagram w
  have view : ClauseLocalBlocks.Presentation (Equiv.refl _) G G :=
    ⟨G,by change (G.relabel id).Perm G; simp,List.forall₂_same.mpr (by simp)⟩
  exact ClauseRegularPadWord.presented A ⟨ClauseBalancedPad.proper _ (ClauseLinearWord.proper w),
    ClauseBalancedPad.linear _ (ClauseLinearWord.linear w)⟩ even (Equiv.refl _) G view Fin.valEmbedding _
    (HistoryCNF.parse_serialize G)

theorem raw_reading (w : Word) :
    ∃p,SpectralRawFormula.parse (file w)=some p ∧ p.names.length=sites w.length ∧
      ∀(i : Fin p.names.length) (b : Bool),mean p.formula (pinned i b)=(rows w.length:ℚ)/8 := by
  let G := diagram w
  let p := SpectralRawFormula.pack (G.relabel Fin.val)
  obtain ⟨e,exactRows,_⟩ := ClauseOccurrenceQuotient.packing_names G (full _) Fin.valEmbedding
  have back : G.relabel e=p.formula := exactRows
  have len : p.formula.length=rows w.length := by
    rw [←back]
    simpa [CNF.relabel,G] using (size w).2
  have names : p.names.length=sites w.length :=
    (show width G=p.names.length by simpa [width] using Fintype.card_congr e).symm.trans (size w).1
  refine ⟨p,by simp [SpectralRawFormula.parse,file,HistoryCNF.parse_serialize,G,p],names,?_⟩
  have sh := (ClauseLinearProbe.shape_rename e.toEmbedding G).mpr ⟨ClauseBalancedPad.regular_proper _ (ClauseLinearWord.proper w),
    ClauseBalancedPad.regular_linear _ (ClauseLinearWord.linear w)⟩
  intro i b
  obtain ⟨j,rfl⟩ := e.surjective i
  have balanced := ClauseBalancedPad.regular_balanced (ClauseLinearWord.diagram w) j
  have counts (s : Bool) : occurrences p.formula (e j) s=occurrences G j s := by
    rw [←back]
    exact ClauseSparseEliminate.renamed_occurrences G e.toEmbedding j s
  rw [←len]
  exact ClauseBalancedPad.balanced_reading _ (back ▸ sh.1) _ ((counts false).trans (balanced.trans (counts true).symm)) b

theorem quadratic (w : Word) : (file w).length≤1000000000000*(w.length+1)^2 := by
  have raw := HistoryCNF.serialize_length (diagram w)
  change (file w).length≤1+(2*(width (diagram w)).size+3)*LocalCNF.records (diagram w) at raw
  rw [(size w).1,records (diagram w) (ClauseBalancedPad.regular_proper _ (ClauseLinearWord.proper w)),(size w).2] at raw
  apply raw.trans
  apply Nat.le_trans (by gcongr; exact Nat.size_le.mpr Nat.lt_two_pow_self :
    _≤1+(2*sites w.length+3)*(4*rows w.length))
  simp only [sites,rows,ClauseLinearWord.sites,ClauseLinearWord.inputClauses,ClauseLinearWord.clauses,
    ClauseAffineBlindSource.tripleCount,ClauseAffineBlindSource.variableCount,ClauseParityFixedInput.spinCount,
    ClauseParityFixedInput.clauses]
  ring_nf
  omega

end PhysicalPnp.ClauseBalancedPadWord
