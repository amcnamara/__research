import PhysicalPnp.ClauseParitySearch
import PhysicalPnp.ClauseParityTernary
import PhysicalPnp.ClauseSpectralVerifier
import PhysicalPnp.SpectralRawFormula

/-! Exact decisions from the original binary input and on the bounded-width
form of every polynomial-clock verifier. -/

namespace PhysicalPnp.ClauseParityVerifier

open LocalReferenceSpin (Formula)
open ClauseParitySearch (decision decision_correct)

def raw (x : Word) := ((SpectralRawFormula.parse x).map (fun p=>decision p.formula)).getD false

theorem raw_correct (x : Word) : raw x=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases h : SpectralRawFormula.parse x <;> simp [raw,h,decision_correct]

def ternaryDecision (F : Formula n) := decision (ClauseParityTernary.compile F)

theorem ternary_correct (F : Formula n) : ternaryDecision F=true ↔ ∃ x,F.eval x=true := by
  rw [ternaryDecision,decision_correct]
  exact nonempty_subtype.symm.trans ((ClauseParityTernary.models F).nonempty_congr.trans nonempty_subtype)

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x=>
  ternaryDecision (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t=ClauseSpectralVerifier.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,ClauseSpectralVerifier.language,ternary_correct,Option.isSome_iff_exists,
    ClauseSpectralCompleteness.full]

theorem p_equals_np_iff : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,ClauseSpectralVerifier.p_equals_np_iff]

theorem verifier_table_size (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    (ClauseWalsh.table (ClauseParityTernary.compile F)).length ≤
      64*(PlanarVerifierReadout.resourcePolynomial V w t).eval x.length := by
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  have area := (PlanarVerifierReadout.verifier_resources V w t x).1
  rw [PlanarSpinGrid.grid_area] at area
  change (Fintype.card (LocalReferenceSpin.Spin F)+1)*(LocalReferenceSpin.cap F+1)≤_ at area
  have cap := (Nat.le_mul_of_pos_left (LocalReferenceSpin.cap F+1) (Nat.zero_lt_succ _)).trans area
  exact (ClauseParityTernary.record_count F).trans (Nat.mul_le_mul_left 64 cap)

end PhysicalPnp.ClauseParityVerifier
