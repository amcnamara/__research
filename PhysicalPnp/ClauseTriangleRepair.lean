import PhysicalPnp.ClauseRenamedRepair
import PhysicalPnp.ClauseEqualityQuotient
import PhysicalPnp.ClauseImplicationTrianglesWork
import PhysicalPnp.ClauseRepairBoard

/-! Discover equality edges in binary implications, merge names, regroup
the resulting bounded clauses, and validate a candidate on the source word. -/

namespace PhysicalPnp.ClauseTriangleRepair

open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (Narrow ByScopeAffine)
open ClauseImplicationTriangles (linked)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

def contract (F : Formula n) := ClauseEqualityQuotient.quotient (linked F) F

theorem models (F : Formula n) : (∃x,(contract F).eval x=true) ↔ ∃x,F.eval x=true :=
  ClauseEqualityQuotient.sat_of_entailed _ F
    (fun x ok i j mem=>ClauseImplicationTriangles.linked_agrees F x ok (i,j) mem)

def load (p : Packed) : Option Result :=
  let r := ClauseEqualityQuotient.compile (linked p.formula)
  let found := ClauseRenamedRepair.run p.formula r (p.formula.relabel r.get)
  found.value.map fun v=>⟨p,v.get⟩

def search (w : Word) := (SpectralRawFormula.parse w).bind load

theorem checked (w : Word) (r : Result) (hit : search w=some r) :
    SpectralRawFormula.parse w=some r.input ∧ r.input.formula.eval r.assignment=true := by
  obtain ⟨p,parsed,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp found
  obtain rfl := eq
  exact ⟨parsed,ClauseRenamedRepair.sound _ _ _ _ hv⟩

theorem certificate (w : Word) (r : Result) (hit : search w=some r) :
    (∃ F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 :=
  ClauseRepairRaw.verified_result w r (checked w r hit).1 (checked w r hit).2

theorem physical (w : Word) (r : Result) (hit : search w=some r) :
    ClauseRepairBoard.reading w (ClauseRepairBoard.fromChecked w r (checked w r hit))=ParityGuardFixedWord.cutoff w.length :=
  (ClauseRepairBoard.reading_eq ..).trans (ClauseRepairBoard.fromChecked_attains ..)

theorem on_affine (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (small : ClauseLocalBlocks.Narrow (contract p.formula)) (closed : ClauseLocalBlocks.ByScopeAffine (contract p.formula)) :
    (search w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨F,hF,pass⟩ := (certificate w r hr).1
    exact ⟨F,hF,r.raw,pass⟩
  · intro sat
    obtain ⟨p',eq,x,hx⟩ := (SpectralRawFormula.parse_sat w).mp sat
    obtain rfl := Option.some.inj (eq.symm.trans parsed)
    obtain ⟨v,hv⟩ := (models p'.formula).mpr ⟨x,hx⟩
    obtain ⟨y,found⟩ := ClauseRenamedRepair.complete p'.formula (ClauseEqualityQuotient.compile (linked p'.formula))
      (contract p'.formula) rfl small closed v hv
    apply Option.isSome_iff_exists.mpr
    refine ⟨⟨p',y.get⟩,?_⟩
    rw [search,parsed]
    exact Option.map_eq_some_iff.mpr ⟨y,found,rfl⟩

end PhysicalPnp.ClauseTriangleRepair
