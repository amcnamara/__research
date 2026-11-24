import PhysicalPnp.FixedSearchDotRadiusScale
import PhysicalPnp.FixedSearchDotSpacerReader
import PhysicalPnp.FixedSearchCalibration

/-! Count distinct physical inputs and apply the radius bound to the
installed data ports of the calibrated, fault-tolerant SAT device. -/
namespace PhysicalPnp.FixedSearch.DotRadius

open QuantumRawParity (Bits)
open ClockedDescription (code decode)
open ClockedDescription.Calibration (dataBits)

theorem cases_injective (j : ℕ) : Function.Injective (casesAt j) := by
  intro p q same
  apply DotWitness.file_injective (dimension j)
  simpa only [casesAt,DotSpacer.population,DotSpacerReader.unspace_file] using congrArg DotSpacerReader.unspace same

def files (j : ℕ) : Finset Word := Finset.univ.image (casesAt j)

theorem file_count (j : ℕ) : (files j).card = 2^(2*dimension j) := by
  simp [files,Finset.card_image_of_injective _ (cases_injective j),Bits,Fintype.card_fun,two_mul,pow_add]

theorem raw_failures (j : ℕ) (c : Word) (small : c.length ≤ 4*j+3) :
    (files j).card ≤ 8*((files j).filter (fun w => (decode c w).isNone)).card := by
  have eq : (files j).filter (fun w => (decode c w).isNone) =
      (ClockedDescription.SharedTests.misses (casesAt j) c).image (casesAt j) := by
    ext w
    simp only [files,ClockedDescription.SharedTests.misses,Finset.mem_filter,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨p,rfl⟩,fail⟩
      exact ⟨p,fail,rfl⟩
    · rintro ⟨p,fail,rfl⟩
      exact ⟨⟨p,rfl⟩,fail⟩
  rw [eq,Finset.card_image_of_injective _ (cases_injective j),files,Finset.card_image_of_injective _ (cases_injective j)]
  exact frequent j c small

/-- An installation under this budget misses at least one in eight
distinct positive files, even with a different admissible fault history
on every input. -/
theorem port_failures (j i u : ℕ) (listed : i ≤ u) (ok : e+s ≤ 239)
    (bench : Word → PhysicalRace.Bench e s) (budget : dataBits i u < 2^(4*j+4)) :
    (files j).card ≤ 8*((files j).filter (fun w => (PhysicalRace.attemptLog (bench w) i u w).1.isNone)).card := by
  have size := (ClockedDescription.Calibration.data_bounds i u listed).2
  have small : (code i u).length ≤ 4*j+3 := by
    by_contra! longer
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show 4*j+4 ≤ (code i u).length by omega)
    omega
  simpa only [ClockedDescription.Calibration.answer ok _ i u listed] using raw_failures j (code i u) small

theorem installed (j i u : ℕ) (listed : i ≤ u) (ok : e+s ≤ 239)
    (bench : Word → PhysicalRace.Bench e s)
    (solves : ∀w∈files j,(PhysicalRace.attemptLog (bench w) i u w).1.isSome = true) :
    2^(4*j+4) ≤ dataBits i u := by
  by_contra! tooFew
  have bad := port_failures j i u listed ok bench tooFew
  have empty : (files j).filter (fun w => (PhysicalRace.attemptLog (bench w) i u w).1.isNone) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro w here miss
    have found := solves w here
    simp_all [Option.isSome_iff_ne_none]
  rw [empty,Finset.card_empty,Nat.mul_zero,file_count] at bad
  exact (Nat.not_lt_of_ge bad) (Nat.two_pow_pos _)

end PhysicalPnp.FixedSearch.DotRadius
