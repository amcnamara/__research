import PhysicalPnp.ClauseHunterWork
import PhysicalPnp.ClauseFrontierForestRawWork

/-! End-to-end indexed cost for the positive-only reader. The raw run parses
and packs the supplied spelling, extracts affine groups, selects its tree,
pins a candidate, emits a raw occurrence mask, and validates that mask. -/
namespace PhysicalPnp.ClauseHunter.Work

open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open SpectralRawFormula (Packed)
open ClauseFrontierAffine (constraints residual)
open ClauseFrontierForest.RawWork (input input_value input_work validate_value)
open private finish finish_work row_work from PhysicalPnp.ClauseFrontierForestRawWork
open private sizes from PhysicalPnp.ClauseFrontierSetupRaw

def report (w : Word) : Meter (Option Word) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+2⟩
  | some p =>
    let kernel := input p.formula
    let search := searchReport kernel.value.1 kernel.value.2
    let written := finish w p search.value
    ⟨written.value,parsed.work+kernel.work+search.work+written.work+5⟩

theorem report_value (w : Word) : (report w).value=ClauseHunter.raw w := by
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [report,ClauseHunter.raw,ClauseLocalBlocks.parsePacked_value,parsed]
  | some p =>
    simp only [report,ClauseHunter.raw,ClauseLocalBlocks.parsePacked_value,parsed,input_value,search_value]
    cases found : candidate p.formula with
    | none => simp [found,finish]
    | some v =>
      have yes := VerifierMaskHornEmit.emit_accepts w p v parsed (candidate_sound p.formula v found)
      have code := VerifierMaskHornEmit.emit_eq w p v parsed
      rw [code] at yes
      simp [finish,validate_value,TourSwitchSAT.emitMask_value,yes,TourSwitchClauseRouter.nativeMask,code,found]

theorem checked (w out : Word) (yes : (report w).value=some out) : BinarySATVerifier.accepts w out=true :=
  raw_checked w out ((report_value w).symm.trans yes)

private theorem mono {m M n N e E w W : ℕ} (a:m≤M) (b:n≤N) (c:e≤E) (d:w≤W) :
    searchCost m n e w≤searchCost M N E W := by
  unfold searchCost prepareCost treeBound stepBound ClauseFrontierForest.Work.walkCost
    ClauseFrontierForest.Work.lowerCost ClauseFrontierForest.Work.volumeCost ClauseFrontierForest.Work.queryCost
    ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound ClauseLocalAffineWork.gaussianBound
    ClauseLocalAffineWork.pivotBound
  gcongr

def bound (L : ℕ) := 35*(L+1)^3+800000*(L+1)^4+searchCost L L (8*L) L+
  11*L+100*(L+1)^3+13

theorem cost_polynomial (L : ℕ) : bound L≤1000000000*(L+1)^7 := by
  unfold bound searchCost prepareCost treeBound stepBound ClauseFrontierForest.Work.walkCost
    ClauseFrontierForest.Work.lowerCost ClauseFrontierForest.Work.volumeCost ClauseFrontierForest.Work.queryCost
    ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound ClauseLocalAffineWork.gaussianBound
    ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

theorem indexed_bound (w : Word) : (report w).work≤bound w.length := by
  cases parsed : SpectralRawFormula.parse w with
  | none =>
    simp only [report,ClauseLocalBlocks.parsePacked_value,parsed]
    have p := ClauseLocalBlocks.parsePacked_work w
    unfold bound
    omega
  | some p =>
    let F := p.formula
    let es := constraints F
    let cs := residual F
    obtain ⟨n,r⟩ := sizes w p parsed
    have size := (LocalCNF.counts_le_records F).1.trans r
    have e := (ClauseFrontierAffine.constraints_size F).trans (Nat.mul_le_mul_left 8 size)
    have small : cs.length≤w.length := (List.length_filter_le ..).trans size
    have width (c) (h:c∈cs) : c.length≤w.length :=
      (row_work F c ((ClauseFrontierAffine.residual_mem F c).mp h).1).trans r
    have parser := ClauseLocalBlocks.parsePacked_work w
    have setup := (input_work F).trans
      ((ClauseFrontierSetup.allowance_mono n r).trans (ClauseFrontierSetup.quartic w.length))
    have budget := (search_budget es cs w.length width).2.trans (mono small n e le_rfl)
    let candidate := (searchReport es cs).value
    have done := finish_work w p parsed candidate
    simp only [report,ClauseLocalBlocks.parsePacked_value,parsed,input_value]
    change (ClauseLocalBlocks.parsePacked w).work+(input F).work+(searchReport es cs).work+
      (finish w p candidate).work+5≤bound w.length
    unfold bound
    omega

/-- Holds for every original binary word, including malformed files and
inconclusive certificates. Units are those of the indexed reader above. -/
theorem raw_work (w : Word) : (report w).work≤1000000000*(w.length+1)^7 :=
  (indexed_bound w).trans (cost_polynomial w.length)

end PhysicalPnp.ClauseHunter.Work
