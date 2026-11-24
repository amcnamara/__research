import PhysicalPnp.ClauseSparseEliminateWitnessWork
import PhysicalPnp.ClauseLocalBlocksPack

/-! Raw preprocessing parses the binary word and packs only names that
actually occur. It sweeps each packed name once. A supplied model of
the residual can then be restored and checked against the original
clauses; obtaining that residual model is a separate computation. -/
namespace PhysicalPnp.ClauseSparseEliminate

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open ClauseLocalBlocks (parsePacked parsePacked_value parsePacked_work)

structure Reduced where
  input : Packed
  pass : Pass (Fin input.names.length)

def compiled (p : Packed) : Reduced := ⟨p,prepare p.formula⟩

def raw (w : Word) : Meter (Option Reduced) :=
  let parsed := parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let run := sweepReport (List.finRange p.names.length) p.formula
    ⟨some ⟨p,run.value⟩,parsed.work+run.work+2*p.names.length+2⟩

theorem raw_value (w : Word) : (raw w).value=(SpectralRawFormula.parse w).map compiled := by
  cases p : SpectralRawFormula.parse w <;> simp [raw,parsePacked_value,p,sweep_value,compiled,prepare]

theorem raw_loaded (w : Word) (r : Reduced) :
    (raw w).value=some r ↔ ∃p,SpectralRawFormula.parse w=some p ∧ compiled p=r := by
  rw [raw_value,Option.map_eq_some_iff]

theorem raw_sat (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃r,(raw w).value=some r ∧ ∃x,r.pass.residual.eval x=true := by
  rw [SpectralRawFormula.parse_sat]
  constructor
  · rintro ⟨p,h,witness,valid⟩
    exact ⟨compiled p,(raw_loaded ..).mpr ⟨p,h,rfl⟩,witness,project_sweep _ _ witness valid⟩
  · rintro ⟨r,h,model⟩
    obtain ⟨p,parsed,rfl⟩ := (raw_loaded ..).mp h
    exact ⟨p,parsed,(sweep_equisat (List.finRange p.names.length) p.formula).mpr model⟩

theorem raw_work (w : Word) :
    (raw w).work≤35*(w.length+1)^3+w.length*(10*w.length+15)+2*w.length+3 := by
  have readCost := parsePacked_work w
  cases hp : SpectralRawFormula.parse w with
  | none => simp only [raw,parsePacked_value,hp]; omega
  | some p =>
    obtain ⟨width,_,records⟩ := SpectralRawFormula.parameter_bounds w p hp
    have run := prepare_work p.formula
    have cap := Nat.mul_le_mul width (by omega : 10*LocalCNF.records p.formula+15≤10*w.length+15)
    simp only [raw,parsePacked_value,hp]
    omega

def recover (r : Reduced) (x : Vector Bool r.input.names.length) : Meter (Option (Vector Bool r.input.names.length)) :=
  checkReport r.input.formula r.pass x

theorem recover_iff (w : Word) (r : Reduced) (loaded : (raw w).value=some r)
    (x : Vector Bool r.input.names.length) :
    (recover r x).value.isSome=r.pass.residual.eval x.get := by
  obtain ⟨p,_,rfl⟩ := (raw_loaded ..).mp loaded
  exact (congrArg Option.isSome (check_value ..)).trans (checked_iff ..)

theorem recover_original (w : Word) (r : Reduced) (loaded : (raw w).value=some r)
    (x y : Vector Bool r.input.names.length) (hit : (recover r x).value=some y) :
    ∃ F : CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval (SpectralRawFormula.extend r.input y.get)=true := by
  obtain ⟨p,parsed,rfl⟩ := (raw_loaded ..).mp loaded
  have valid := checked_sound p.formula (prepare p.formula) x y ((check_value ..).symm.trans hit)
  obtain ⟨F,source,rfl⟩ := (SpectralRawFormula.parse_eq ..).mp parsed
  refine ⟨F,source,(HotReadout.violations_zero ..).mp ?_⟩
  exact (SpectralRawFormula.extend_energy F y.get).trans ((EqualityChainCut.zero_violations ..).mpr valid)

/-- Entire indexed work for one preprocessing pass and validation of one
supplied residual vector, measured against the original binary word. -/
theorem raw_and_recover_work (w : Word) (r : Reduced) (loaded : (raw w).value=some r)
    (x : Vector Bool r.input.names.length) :
    (raw w).work+(recover r x).work≤60*(w.length+1)^3 := by
  obtain ⟨p,parsed,rfl⟩ := (raw_loaded ..).mp loaded
  obtain ⟨width,_,records⟩ := SpectralRawFormula.parameter_bounds w p parsed
  have back := check_work (List.finRange p.names.length) p.formula x
  rw [List.length_finRange] at back
  have cap := Nat.mul_le_mul width (by omega :
    2*LocalCNF.records p.formula+p.names.length+4≤3*w.length+4)
  have run := raw_work w
  change (raw w).work+(checkReport p.formula (prepare p.formula) x).work≤_
  change (checkReport p.formula (prepare p.formula) x).work≤_ at back
  apply (Nat.add_le_add run back).trans
  calc
    _ ≤ (35*(w.length+1)^3+w.length*(10*w.length+15)+2*w.length+3)+
        (w.length*(3*w.length+4)+2*w.length+4) := by omega
    _ ≤ _ := by ring_nf; omega

end PhysicalPnp.ClauseSparseEliminate
