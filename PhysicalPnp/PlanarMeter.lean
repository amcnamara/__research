import PhysicalPnp.PlanarVerifierReadout
import PhysicalPnp.PlanarRecords
import PhysicalPnp.RationalReconstruction

/-! An end-to-end specification from finite binary meter ticks to verifier counts
on a nearest-neighbor apparatus obeying the spatial storage cap. -/

namespace PhysicalPnp.PlanarMeter

open LocalReferenceSpin HotReadout PlanarVerifierReadout

variable {d v m : ℕ}

private theorem sector_sum (i : Fin v) (m : ℕ) (f : PlanarSpinGrid.State v m → ℚ) :
    (∑ s, f s) = (∑ s : PlanarSpinGrid.Sector i m false, f s.val) +
      (∑ s : PlanarSpinGrid.Sector i m true, f s.val) := by
  rw [← (PlanarVerifierReadout.splitSectors i m).sum_comp f,Fintype.sum_sigma,Fintype.sum_bool]
  exact add_comm _ _

def lamp (F : Formula d) (s : PlanarSpinGrid.State (rows F) (columns F)) : ℚ :=
  if s (.horizontal (refRow F) 0) then 1 else 0

/-- The sector ratio is the ordinary single-spin expectation in the unpinned full Gibbs law. -/
theorem sampled_spin (F : Formula d) (w k : ℕ) :
    HotSampling.thermal (PlanarSpinGrid.energy (problem F)) (radix w k (maxEnergy F)) (lamp F) =
      population F w k := by
  let z := fugacity (radix w k (maxEnergy F))
  let E := PlanarSpinGrid.energy (problem F)
  change (∑ a, z^E a * lamp F a) / (∑ a, z^E a) = _
  rw [sector_sum (refRow F) (columns F) (fun a => z^E a*lamp F a),
    sector_sum (refRow F) (columns F) (fun a => z^E a)]
  have off (a : PlanarSpinGrid.Sector (refRow F) (columns F) false) : lamp F a.val=0 := by
    simp [lamp,a.property]
  have on (a : PlanarSpinGrid.Sector (refRow F) (columns F) true) : lamp F a.val=1 := by
    simp [lamp,a.property]
  simp only [off,on,mul_zero,mul_one,Finset.sum_const_zero,zero_add]
  rfl

theorem prepare_rate (F : Formula d) (w k : ℕ) :
    1/2 ≤ HotSampling.rate (PlanarSpinGrid.energy (problem F)) (radix w k (maxEnergy F)) :=
  HotSampling.half_rate _ (PlanarSpinGrid.energy_le (problem F)) _ _

theorem places (F : Formula d) (w k : ℕ) :
    RationalReconstruction.gridBits (2^recordBits F w k) = 2*recordBits F w k+3 := by
  rw [RationalReconstruction.gridBits,Nat.log2_two_pow]
  omega

theorem candidate_budget (F : Formula d) (w k : ℕ) (ticks : ℤ) :
    let K := 2^recordBits F w k
    let h := RationalReconstruction.gridBits K
    (RationalReconstruction.choices K (RationalReconstruction.dyadic ticks h)).length ≤ 4*recordBits F w k+9 := by
  dsimp only
  have b := RationalReconstruction.dyadic_choice_count (2^recordBits F w k) ticks
    (RationalReconstruction.gridBits (2^recordBits F w k))
  rw [places] at b ⊢
  omega

theorem verifier_places (V : Machine) (s p : Polynomial ℕ) (k : ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    RationalReconstruction.gridBits (2^recordBits F w k) ≤
      (2*precisionPolynomial V s p k+3).eval x.length := by
  dsimp only
  rw [places]
  have bound := verifier_recordBits V s p k x
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] using
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) 3

/-- A finite signed reading. An invalid fraction window returns none. -/
def readTicks (F : Formula d) (w k : ℕ) (ticks : ℤ) : Option ℕ :=
  let K := 2^recordBits F w k
  (RationalReconstruction.decode K (RationalReconstruction.dyadic ticks (RationalReconstruction.gridBits K))).map
    (fun u => ReferenceReadout.decode (radix w k (maxEnergy F)-1) (ReferenceReadout.odds u))

theorem ticks_correct (F : Formula d) (w k : ℕ) (ticks : ℤ) :
    let h := RationalReconstruction.gridBits (2^recordBits F w k)
    |population F w k-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      readTicks F w k ticks = some (read F w k) := by
  dsimp only
  intro near
  have band := population_band F w k
  rw [readTicks,RationalReconstruction.decode_grid (by linarith only [band.1]) (by linarith only [band.2])
    (denominator_bound F w k) ticks near]
  rfl

/-- Every probability has at least one admissible binary reading of the claimed width. -/
theorem report_exists (u : ℚ) (h : ℕ) :
    ∃ ticks : ℤ, |u-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h := by
  let scale : ℚ := 2^h
  have pos : 0<scale := by dsimp [scale]; positivity
  let ticks := ⌊u*scale⌋
  refine ⟨ticks,?_⟩
  have lo : (ticks:ℚ)≤u*scale := Int.floor_le _
  have hi : u*scale<(ticks:ℚ)+1 := Int.lt_floor_add_one _
  have eq : RationalReconstruction.dyadic ticks h = (ticks:ℚ)/scale := by
    simp [RationalReconstruction.dyadic,Rat.divInt_eq_div,scale]
  rw [eq,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ pos).mpr lo))]
  change u-ticks/scale ≤ 1/scale
  apply (le_div_iff₀ pos).mpr
  rw [sub_mul,div_mul_cancel₀ _ pos.ne']
  linarith

/-- The h-place observation of one boundary spin yields every accepting certificate
count on the original verifier word within the specified one-cell error. -/
theorem verifier_reading (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t) (ticks : ℤ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let h := 2*recordBits F w k+3
    |population F w k-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      readTicks F w k ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  rw [← places,← PlanarVerifierReadout.verifier_count V x w t k total]
  exact ticks_correct _ _ _ _

/-- The same verifier, words, grid and temperature certify all three conditions.
The binary report's error is an explicit measurement premise. -/
theorem realization (V : Machine) (x : Word) (w t k : ℕ) (total : Thermal.TotalAt V x w t)
    {planck faceArea : ℝ} (hp : 0<planck) (scale : 2*planck*Real.log 16 ≤ faceArea) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    (∀ R : Finset AreaSimulation.Point,
      Real.log (PlanarRecords.observations (rows F) (columns F) R).card ≤
        (AreaSimulation.boundary R).card*faceArea/(4*planck)) ∧
    1/2 ≤ HotSampling.rate (PlanarSpinGrid.energy (problem F)) (radix w k (maxEnergy F)) ∧
    ∀ ticks : ℤ, let h := 2*recordBits F w k+3
      |HotSampling.thermal (PlanarSpinGrid.energy (problem F)) (radix w k (maxEnergy F)) (lamp F)
        - RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
        readTicks F w k ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  refine ⟨fun R => PlanarRecords.entropy (rows F) (columns F) R hp scale, prepare_rate F w k,?_⟩
  intro ticks
  rw [sampled_spin]
  exact verifier_reading V x w t k total ticks

end PhysicalPnp.PlanarMeter
