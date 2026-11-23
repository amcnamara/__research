import PhysicalPnp.ClauseAffineFilter
import PhysicalPnp.ClauseLocalBlocks
import PhysicalPnp.SpectralRawSearch

/-! Read an ordinary binary CNF, share the names that actually occur,
try one assignment, and check it against every original packed clause.
The result carries the lookup table for its original numeric names. -/

namespace PhysicalPnp.ClauseRepairRaw

open ClauseLocalAffine (Bits Block Pass)
open ClauseLocalBlocks (Narrow ByScopeAffine fits groups)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

inductive Method where
  | linear
  | filtered

def Method.tryBlocks (method : Method) (bs : List (Block n)) : Option (Bits n) :=
  match method with
  | .linear => ClauseLocalAffine.solve bs
  | .filtered => ClauseAffineFilter.solve bs

def Method.sufficient (method : Method) (bs : List (Block n)) : Prop :=
  match method with
  | .linear => ∀B∈bs,B.Affine
  | .filtered => ∀B∈ClauseAffineFilter.refineBlocks bs,B.Affine

theorem Method.complete (method : Method) (bs : List (Block n)) (h : method.sufficient bs)
    (a : Bits n) (pass : Pass bs a) : ∃y,method.tryBlocks bs=some y := by
  cases method
  · exact ClauseLocalAffine.complete_affine bs h a pass
  · exact ClauseAffineFilter.complete bs h a pass

theorem Method.sound (method : Method) (bs : List (Block n)) (a : Bits n)
    (hit : method.tryBlocks bs=some a) : Pass bs a := by
  cases method
  · exact ClauseLocalAffine.sound bs a hit
  · exact ClauseAffineFilter.sound bs a hit

def load (method : Method) (p : Packed) : Option Result :=
  if fits p.formula then
    (method.tryBlocks (groups p.formula)).bind fun a=>
      if p.formula.eval a then some ⟨p,a⟩ else none
  else none

def search (method : Method) (w : Word) := (SpectralRawFormula.parse w).bind (load method)

theorem verified_result (w : Word) (r : Result) (parsed : SpectralRawFormula.parse w=some r.input)
    (checked : r.input.formula.eval r.assignment=true) :
    (∃ F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  cases r with
  | mk p a =>
    obtain ⟨F,original,packed⟩ := (SpectralRawFormula.parse_eq ..).mp parsed
    change SpectralRawFormula.pack F=p at packed
    subst p
    have zero := (EqualityChainCut.zero_violations ..).mpr checked
    refine ⟨⟨F,original,?_⟩,?_⟩
    · apply (HotReadout.violations_zero ..).mp
      rw [Result.raw,SpectralRawFormula.extend_energy]
      exact zero
    · exact (EqualityChainCut.candidate_weight _ _).trans (by rw [zero]; decide)

theorem certificate (method : Method) (w : Word) (r : Result) (hit : search method w=some r) :
    (∃ F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  obtain ⟨p,parsed,found⟩ := Option.bind_eq_some_iff.mp hit
  cases small : fits p.formula <;> simp [load,small] at found
  cases made : method.tryBlocks (groups p.formula) with
  | none => simp [made] at found
  | some a =>
    cases checked : p.formula.eval a <;> simp [made,checked] at found
    subst r
    exact verified_result w _ parsed checked

theorem sound (method : Method) (w : Word) (hit : (search method w).isSome=true) :
    HistoryCNF.BinarySAT w := by
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨F,parsed,ok⟩ := (certificate method w r hr).1
  exact ⟨F,parsed,r.raw,ok⟩

theorem on_sufficient (method : Method) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (small : Narrow p.formula) (closed : method.sufficient (groups p.formula)) :
    (search method w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  refine ⟨sound method w,fun sat=>?_⟩
  obtain ⟨x,pass⟩ := (ClauseLocalBlocks.parsed_sat w p parsed small).mp sat
  obtain ⟨a,found⟩ := method.complete _ closed x pass
  have valid := (ClauseLocalBlocks.exact _ small a).mp (method.sound _ a found)
  simp [search,parsed,load,(ClauseLocalBlocks.fits_iff ..).mpr small,found,valid]

theorem on_affine (method : Method) (w : Word) (p : SpectralRawFormula.Packed)
    (parsed : SpectralRawFormula.parse w=some p) (small : ClauseLocalBlocks.Narrow p.formula)
    (closed : ClauseLocalBlocks.ByScopeAffine p.formula) :
    (search method w).isSome=true ↔ HistoryCNF.BinarySAT w := by
  apply on_sufficient method w p parsed small
  have affine := ClauseLocalBlocks.groups_affine p.formula closed
  cases method
  · exact affine
  · exact ClauseAffineFilter.still_affine _ affine

end PhysicalPnp.ClauseRepairRaw
