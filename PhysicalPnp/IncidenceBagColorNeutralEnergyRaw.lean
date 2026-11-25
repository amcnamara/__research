import PhysicalPnp.IncidenceBagColorNeutralEnergy
import PhysicalPnp.HistoryWriterReduction

/-! Zero energy on the original binary SAT input. A candidate state needs
one Boolean spin per distinct name and three-color private row sites. The
energy has a linear number of bounded-arity terms in the original length. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Energy
open Std.Sat

def available (x : Word) : Prop :=
  ∃ p : SpectralRawFormula.Packed,SpectralRawFormula.parse x=some p ∧
    ∃ s : State p.formula,value p.formula s=0

theorem raw_zero (x : Word) : available x ↔ HistoryCNF.BinarySAT x := by
  rw [SpectralRawFormula.parse_sat]
  apply exists_congr
  intro p
  exact and_congr_right (fun _ => (exists_iff p.formula).trans (compile_iff p.formula))

def terms (F : CNF (Fin n)) := (F.map (fun c=>(rowLinks c).length+c.length)).sum

theorem term_count (F : CNF (Fin n)) : terms F=3*F.length+7*(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have size : (rowLinks c).length=3+6*c.length:=by simpa only [SAT.row,SAT.rename,List.length_map] using (row_sizes c).2
    change (rowLinks c).length+c.length+terms F=_
    rw [size,ih]
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Each literal cell has two private helpers and an output carry. Each
row has an initial carry. The normalized common palette is fixed. -/
def spins (F : CNF (Fin n)) := n + F.length + 3*(F.map List.length).sum

theorem resource (p : SpectralRawFormula.Packed) (x : Word) (got : SpectralRawFormula.parse x=some p) :
    spins p.formula ≤ 2*x.length ∧ terms p.formula ≤ 3*x.length := by
  have h:=SpectralRawFormula.parse_budget x p got
  rw [spins,term_count]
  omega

/-- An exhaustive decision procedure over the explicitly finite physical
states. Its worst-case search is not assigned a polynomial clock. -/
def zeroDecision (x : Word) : Bool := (SpectralRawFormula.parse x).any fun p =>
  decide (∃ s : State p.formula,value p.formula s=0)

theorem zeroDecision_correct (x : Word) : zeroDecision x=true ↔ available x := by
  cases parsed:SpectralRawFormula.parse x <;> simp [zeroDecision,available,parsed]

theorem native_zero_iff : InP zeroDecision ↔ PEqualsNP := by
  have eq : zeroDecision=HistoryCNF.binarySATLanguage := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [zeroDecision_correct,raw_zero,HistoryCNF.binarySATLanguage_correct]
  rw [eq,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Energy
