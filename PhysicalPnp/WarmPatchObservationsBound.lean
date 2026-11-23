import PhysicalPnp.WarmPatchObservations
import PhysicalPnp.WarmCableBand

namespace PhysicalPnp.WarmPatchObservations

open IsingPatchNetwork (Cable Patches)

/-- One equilibrium observation with arbitrary feasible public patch conditioning. -/
theorem one_round (hN : 0<N) (neg alt : Cable N → Bool) (w f : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) (bounded : ∀a,0≤f a ∧ f a≤1) :
    |mean neg w f - mean alt w f| ≤ 6*(1/2:ℚ)^N := by
  let eps := (1/2:ℚ)^N
  have e0 : 0≤eps := by dsimp [eps]; positivity
  have e1 : eps≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have r : 1≤1+eps := by linarith
  have cmp (s : Cable N → Bool) := single_error s r (fun a => WarmCableBand.pointwise s a hN)
    w f nonneg support bounded
  have triangle := abs_sub_le (mean neg w f) (blindMean w f) (mean alt w f)
  rw [abs_sub_comm (blindMean w f)] at triangle
  change _ ≤ 6*eps
  nlinarith only [triangle,cmp neg,cmp alt,mul_nonneg e0 (sub_nonneg.mpr e1)]

end PhysicalPnp.WarmPatchObservations
