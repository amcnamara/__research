import PhysicalPnp.ClauseEvenPadPacked
import PhysicalPnp.ClauseLinearWord
import PhysicalPnp.ClauseLinearTwoProbeRaw

/-! Every raw SAT word has an equivalent proper linear ternary encoding in
which all occurring variables are mixed, all degrees are even, both clamp
scans admit every setting, and three signed preprocessors leave the actual
packed input unchanged. A host assignment still decides the original word. -/

namespace PhysicalPnp.ClauseEvenPadWord

open LocalReferenceSpin (Formula)
open ClauseEvenPadBarriers (Stalled)
open ClauseLinearProbe (Proper Linear)
open private records from PhysicalPnp.ClauseLinearWord

def diagram (w : Word) := ClauseEvenPad.formula (ClauseLinearWord.diagram w)
def file (w : Word) := HistoryCNF.serialize (diagram w)

theorem equivalent (w : Word) : HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w := by
  rw [file,HistoryCNF.serialize_sat_iff,diagram,ClauseEvenPad.model_iff,←HistoryCNF.serialize_sat_iff]
  exact ClauseLinearWord.equivalent w

theorem proper (w : Word) : Proper (diagram w) := ClauseEvenPad.proper _ (ClauseLinearWord.proper w)
theorem linear (w : Word) : Linear (diagram w) := ClauseEvenPad.linear _ (ClauseLinearWord.linear w)

theorem observed (w : Word) :
    (∃p,SpectralRawFormula.parse (file w)=some p ∧ Stalled p.formula) ∧
    ClauseLinearProbe.rawRefutes (file w)=some false ∧ ClauseLinearTwoProbe.raw (file w)=some false :=
  ⟨ClauseEvenPadBarriers.padded_spelling _ (ClauseLinearWord.proper w) (ClauseLinearWord.linear w)
    Fin.valEmbedding _ (HistoryCNF.parse_serialize _),
    ClauseLinearProbe.serialized_false _ (proper w) (linear w),
    ClauseLinearTwoProbe.serialized_clear _ (proper w) (linear w)⟩

private def width {n : ℕ} (_ : Formula n) := n

private theorem base_width (w : Word) : width (ClauseLinearWord.diagram w)=ClauseLinearWord.sites w.length := by
  unfold width
  simp only [ClauseLinearWord.sites,ClauseLinearWord.inputClauses,(ClauseAffineBlindSource.sizes w).1,
    (ClausePairBlindWord.sizes w).1,Nat.mul_comm]

theorem file_size (w : Word) :
    (file w).length ≤ 1+(2*(22*ClauseLinearWord.sites w.length).size+3)*
      (4*(ClauseLinearWord.clauses w.length+15*ClauseLinearWord.sites w.length)) := by
  let F := ClauseLinearWord.diagram w
  have counts := ClauseEvenPad.resources F
  have wid : width (diagram w)=22*ClauseLinearWord.sites w.length :=
    counts.1.trans (congrArg (22*·) (base_width w))
  have rows : (diagram w).length≤ClauseLinearWord.clauses w.length+15*ClauseLinearWord.sites w.length := by
    change (ClauseEvenPad.formula F).length≤_
    apply counts.2.trans_eq
    exact congrArg₂ (·+·) (ClauseLinearWord.size w) (congrArg (15*·) (base_width w))
  have h := HistoryCNF.serialize_length (diagram w)
  change (file w).length≤1+(2*(width (diagram w)).size+3)*LocalCNF.records (diagram w) at h
  rw [wid,records _ (proper w)] at h
  exact h.trans (by gcongr)

theorem quadratic (w : Word) : (file w).length ≤ 2400000000*(w.length+1)^2 := by
  apply (file_size w).trans
  have addr (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  apply Nat.le_trans (by gcongr; apply addr : _≤1+(2*(22*ClauseLinearWord.sites w.length)+3)*
    (4*(ClauseLinearWord.clauses w.length+15*ClauseLinearWord.sites w.length)))
  simp only [ClauseLinearWord.sites,ClauseLinearWord.inputClauses,ClauseLinearWord.clauses,
    ClauseAffineBlindSource.tripleCount,ClauseAffineBlindSource.variableCount,ClauseParityFixedInput.spinCount,
    ClauseParityFixedInput.clauses]
  ring_nf
  omega

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x=>
  HistoryCNF.binarySATLanguage (file (HistoryCNF.serialize (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))))

theorem same_language (V : Machine) (w t : Polynomial ℕ) : language V w t=ClauseParityVerifier.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,HistoryCNF.binarySATLanguage_correct,equivalent,HistoryCNF.serialize_sat_iff,
    ClauseParityVerifier.language,ClauseParityVerifier.ternary_correct]

theorem p_equals_np_iff : PEqualsNP ↔ ∀(V : Machine) (w t : Polynomial ℕ),
    (∀x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,ClauseParityVerifier.p_equals_np_iff]

end PhysicalPnp.ClauseEvenPadWord
