import PhysicalPnp.ProductFieldGibbs
import PhysicalPnp.ClauseProductMeanDecode
import PhysicalPnp.ClauseSpectralVerifier
import PhysicalPnp.SpectralRawFormula

/-! Program existence at a fixed bath temperature with a constant detector
margin, on ordinary binary CNF and on every original bounded verifier. -/

namespace PhysicalPnp.ProductFieldVerifier

open LocalReferenceSpin (Formula)
open ClauseProductMean (mean Bounds decode)
open ProductFieldGibbs (prepare)

theorem impossible (F : Formula n) (no : ¬∃ x,F.eval x=true) (p : Fin n→ℚ) (valid : Bounds p) :
    1≤mean F p := by
  by_contra! h
  exact no ⟨decode F p,ClauseProductMean.decode_model F p valid h⟩

def decision (F : Formula n) := decide (∃ w : Fin n→Bool,mean F (prepare F w)<3/4)

theorem correct (F : Formula n) : decision F=true ↔ ∃ x,F.eval x=true := by
  rw [decision,decide_eq_true_eq]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,ClauseProductMean.decode_model F (prepare F w)
      (ProductFieldGibbs.valid _ (by norm_num) _ _) (by linarith)⟩
  · rintro ⟨w,h⟩
    exact ⟨w,by linarith [(ProductFieldGibbs.ready F w h).1]⟩

/-- Even if every programmed mean is reported with independent adversarial
absolute error up to one eighth, the same decision threshold suffices. -/
theorem meter (F : Formula n) (report : (Fin n→Bool)→ℚ)
    (accurate : ∀ w, |report w-mean F (prepare F w)|≤1/8) :
    (∃ w,report w<3/4) ↔ ∃ a,F.eval a=true := by
  constructor
  · rintro ⟨w,h⟩
    have lo := (abs_le.mp (accurate w)).1
    exact ⟨_,ClauseProductMean.decode_model F (prepare F w)
      (ProductFieldGibbs.valid _ (by norm_num) _ _) (by linarith)⟩
  · rintro ⟨w,h⟩
    have hi := (abs_le.mp (accurate w)).2
    exact ⟨w,by linarith [(ProductFieldGibbs.ready F w h).1]⟩

def raw (x : Word) := ((SpectralRawFormula.parse x).map (fun p => decision p.formula)).getD false

theorem raw_correct (x : Word) : raw x=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse x <;> simp [raw,h,correct]

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  decision (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t=ClauseSpectralVerifier.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,ClauseSpectralVerifier.language,correct,Option.isSome_iff_exists,ClauseSpectralCompleteness.full]

theorem p_equals_np_iff : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,ClauseSpectralVerifier.p_equals_np_iff]

end PhysicalPnp.ProductFieldVerifier
