import PhysicalPnp.DetectorPlacementQuenchReadout
import PhysicalPnp.ClauseConditionedMatched
import PhysicalPnp.ClauseSyndromeRailsRaw
import PhysicalPnp.BinarySATPhysical

/-! Drive the detector with the signs actually marked on a raw public file.
The run reads selected positive literals directly. An independently verified
occurrence mask supplies a satisfying program and a calibrated probability. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open Std.Sat SpectralRawFormula

def direction (v mask : Word) (p : Packed) : Fin p.names.length → Bool :=
  restrict p (fun i=>decide ((i,true)∈BinarySATGrammar.selected v mask))

theorem direction_correct (v mask : Word) (p : Packed) (parsed : parse v=some p)
    (good : BinarySATVerifier.accepts v mask=true) : p.formula.eval (direction v mask p)=true := by
  let sel : BinarySATPhysical.Selection v:=⟨mask,(BinarySATMembership.accepts_iff ..).mp good⟩
  obtain ⟨F,h,valid⟩:=BinarySATPhysical.assignment_correct v sel
  have pk : pack F=p := by simpa [parse,h] using parsed
  subst p
  have zero := (HotReadout.violations_zero ..).mpr valid
  have restricted := (restrict_energy F (BinarySATPhysical.assignment v sel)).trans zero
  exact (HotReadout.violations_zero ..).mp restricted

noncomputable def proposal (v mask : Word) : ℝ :=
  match parse v with
  | none=>0
  | some p=>Locality.scheduleHit p.formula
      (schedule p.formula (calibration p.formula (levels p.names.length)) (direction v mask p))

theorem accepted_drive (v mask : Word) (good : BinarySATVerifier.accepts v mask=true) :
    1/2≤proposal v mask := by
  obtain ⟨p,parsed,_,_⟩ := (parse_sat v).mp ((HistoryCNF.binarySATLanguage_correct v).mp
    ((BinarySATGrammar.sat_iff v).mpr ⟨mask,(BinarySATMembership.accepts_iff ..).mp good⟩))
  simpa only [proposal,parsed] using (half_iff p.formula _).mpr (direction_correct v mask p parsed good)

noncomputable def launch (v : Word) (out : Option Word) : ℝ :=
  match out with
  | none=>0
  | some mask=>proposal v mask

theorem launch_iff (v : Word) (out : Option Word)
    (checked : ∀m,out=some m → BinarySATVerifier.accepts v m=true) :
    1/2≤launch v out ↔ out.isSome=true := by
  cases out with
  | none=>norm_num [launch]
  | some m=>simpa [launch] using accepted_drive v m (checked m rfl)

/-- The actual one-pin program supplies the drive on the positive 196-bit file
and returns no proposal on the negative file with the same initial pair table. -/
theorem conditioned_launch (odd : Bool) :
    let v:=ClauseHunter.matchedWord odd
    1/2≤launch v (ClauseConditioned.Raw.report v).value ↔ odd=true := by
  dsimp only
  rw [launch_iff,ClauseConditioned.Matched.actual]
  exact ClauseConditioned.Raw.checked _

theorem rail_launch (v : Word) :
    1/2≤launch v (ClauseSyndrome.Rails.raw v) ↔ HistoryCNF.BinarySAT v :=
  (launch_iff v _ (ClauseSyndrome.Rails.checked v)).trans (ClauseSyndrome.Rails.raw_complete v)

end PhysicalPnp.DetectorPlacement.Quench
