import PhysicalPnp.SpectralRawFormula
import PhysicalPnp.ClauseSpectralCompleteness

/-! An executable degree-limited search directly on the public binary SAT
word. Only its parsed occurrence names are assigned dense bits. The solver
returns an assignment when it finds a positive polynomial score. -/

namespace PhysicalPnp.SpectralRawSearch

open Std.Sat
open SpectralRawFormula (Packed parse pack extend)
open ClauseSpectralSearch (witness polynomialScore)

structure Result where
  input : Packed
  assignment : Fin input.names.length → Bool

def Result.raw (r : Result) : ℕ → Bool := extend r.input r.assignment

def search (budget : Packed → ℕ) (x : Word) : Option Result := do
  let p ← parse x
  let a ← witness p.formula (budget p)
  return ⟨p,a⟩

def solve (x : Word) (d : ℕ) : Bool := (search (fun _ => d) x).isSome

def fullSolve (x : Word) : Bool := (search (fun p => p.formula.length-1) x).isSome

theorem hit (budget : Packed → ℕ) (x : Word) (r : Result) (ok : search budget x=some r) :
    parse x=some r.input ∧ witness r.input.formula (budget r.input)=some r.assignment := by
  cases hp : parse x with
  | none => simp [search,hp] at ok
  | some p =>
    cases ha : witness p.formula (budget p) with
    | none => simp [search,hp,ha] at ok
    | some a =>
      have same : (⟨p,a⟩ : Result)=r := by simpa [search,hp,ha] using ok
      subst r
      exact ⟨rfl,ha⟩

theorem present (budget : Packed → ℕ) (x : Word) : (search budget x).isSome=true ↔
    ∃ p,parse x=some p ∧ ∃ a,witness p.formula (budget p)=some a := by
  cases hp : parse x with
  | none => simp [search,hp]
  | some p => cases ha : witness p.formula (budget p) <;> simp [search,hp,ha]

theorem malformed (x : Word) (bad : HistoryCNF.parse x=none) (budget : Packed → ℕ) : search budget x=none := by
  simp [search,SpectralRawFormula.parse,bad]

theorem sound (x : Word) (d : ℕ) (ok : solve x d=true) : HistoryCNF.BinarySAT x := by
  obtain ⟨p,h,a,found⟩ := (present ..).mp ok
  exact (SpectralRawFormula.parse_sat x).mpr ⟨p,h,a,ClauseSpectralSearch.sound _ _ _ found⟩

/-- A returned dense assignment has a concrete extension to the original
numeric labels and a cut of weight minus two in the compiled physical device. -/
theorem certificate (budget : Packed → ℕ) (x : Word) (r : Result) (ok : search budget x=some r) :
    (∃ F : CNF ℕ,HistoryCNF.parse x=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨parsed,found⟩ := hit budget x r ok
  refine ⟨?_,ClauseSpectralSearch.cut _ _ _ found⟩
  obtain ⟨F,hF,packed⟩ := (SpectralRawFormula.parse_eq ..).mp parsed
  refine ⟨F,hF,?_⟩
  cases r with
  | mk p a =>
    change pack F=p at packed
    subst p
    apply (HotReadout.violations_zero ..).mp
    rw [Result.raw,SpectralRawFormula.extend_energy]
    exact (EqualityChainCut.zero_violations ..).mpr (ClauseSpectralSearch.sound _ _ _ found)

theorem recognizes (x : Word) (d : ℕ) : solve x d=true ↔
    ∃ p,parse x=some p ∧ ∃ q : Polynomial ℚ,q.natDegree≤d ∧ 0<polynomialScore p.formula q := by
  unfold solve
  rw [present]
  simp_rw [ClauseSpectralSearch.recognizes]

/-- The level set is a sufficient condition on the instance. Its members
are not supplied to the algorithm. -/
def Few (x : Word) (d : ℕ) : Prop :=
  ∀ F,HistoryCNF.parse x=some F → ∃ L : Finset ℕ,L.card≤d ∧ (∀ r∈L,1<r) ∧
    ∀ a,1<HotReadout.violations F a → HotReadout.violations F a∈L

theorem on_levels (x : Word) (d : ℕ) (few : Few x d) : solve x d=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct]
  refine ⟨sound x d,?_⟩
  rintro ⟨F,hF,w,hw⟩
  have parsed : parse x=some (pack F) := by simp [SpectralRawFormula.parse,hF]
  obtain ⟨L,size,above,cover⟩ := few F hF
  have dense : ClauseSpectralCompleteness.Covers (pack F).formula L := by
    intro a high
    rw [←SpectralRawFormula.extend_energy] at high ⊢
    exact cover _ high
  apply (present ..).mpr
  exact ⟨pack F,parsed,(ClauseSpectralCompleteness.on_levels _ _ L size above dense).mpr
    ((SpectralRawFormula.sat_iff F).mp ⟨w,hw⟩)⟩

theorem full (x : Word) : fullSolve x=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [fullSolve,present,HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  simp_rw [ClauseSpectralCompleteness.full]

end PhysicalPnp.SpectralRawSearch
