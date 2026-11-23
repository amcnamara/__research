import PhysicalPnp.ClauseAffineBlindSource
import PhysicalPnp.ClauseAffineScopeRaw
import PhysicalPnp.ClauseParityVerifier

/-! On an equivalent ordinary input for every verifier, a full-space affine
relaxation can coexist with either decision. The raw algorithm always produces
the same negative candidate result. -/

namespace PhysicalPnp.ClauseAffineBlindWord

open ClauseAffineBlindSource (diagram file)

theorem rejects (method : ClauseRepairRaw.Method) (w : Word) : ClauseRepairRaw.search method (file w)=none := by
  obtain ⟨distinct,rows⟩ := ClauseOccurrenceCycle.encode_proper (ClauseAffineBlindSource.triples w)
    (ClauseOccurrencePadding.three (ClauseParityFixedInput.board w))
  apply ClauseAffineScopeRaw.serialized_failure method (diagram w) _ (ClauseAffineBlindSource.bad_zero w)
  exact ⟨distinct,fun c hc=>⟨(rows c hc).1,by rcases (rows c hc).2 with h|h <;> omega⟩⟩

def verifierFile (V : Machine) (w t : Polynomial ℕ) (x : Word) :=
  file (HistoryCNF.serialize (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)))

def language (V : Machine) (w t : Polynomial ℕ) : Language :=
  fun x=>HistoryCNF.binarySATLanguage (verifierFile V w t x)

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t=ClauseParityVerifier.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,verifierFile,HistoryCNF.binarySATLanguage_correct,ClauseAffineBlindSource.equivalent,
    HistoryCNF.serialize_sat_iff,ClauseParityVerifier.language,ClauseParityVerifier.ternary_correct]

theorem p_equals_np_iff : PEqualsNP ↔ ∀(V : Machine) (w t : Polynomial ℕ),
    (∀x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,ClauseParityVerifier.p_equals_np_iff]

theorem attempted (method : ClauseRepairRaw.Method) (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    ClauseRepairRaw.search method (verifierFile V w t x)=none := rejects method _

end PhysicalPnp.ClauseAffineBlindWord
