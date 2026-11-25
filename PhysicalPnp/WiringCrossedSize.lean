import PhysicalPnp.WiringCrossedReadout
import PhysicalPnp.SharingCircleSection
import PhysicalPnp.SharingCircleSize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The number of three-use sites is linear in the number of sections
and exceeds every fixed multiple of log(input length) eventually on all
canonical crossed programs. Arbitrary external names have their own bit cost. -/
namespace PhysicalPnp.WiringCrossed

open SharingCircle Filter
open scoped Topology

theorem geometry (ps : Program k) (nonempty : 0<k) :
    (Finset.univ.filter (fun u : Site (12*k)=>(incident (rot _) (wires ps) u).card=3)).card=12*k ∧
    (∀u v : Site (12*k),Path (rot _) (wires ps) u v) ∧
    (∀j : Junction (12*k),(triple (rot _) (wires ps) j).sites.Nodup) ∧
    (file ps).length+1 ≤ 50000*k^2 := by
  have many : 2≤12*k := by omega
  have size := polynomial_size (rot _) (wires ps)
  change (file ps).length ≤ 1+(8*(12*k)+3)*(39*(12*k)) at size
  refine ⟨Section.three_count _ many _,connected _,proper_triples _ _ (rot_free _ many),?_⟩
  nlinarith only [size,Nat.mul_le_mul_left k nonempty,nonempty]

theorem superlog (C : ℝ) (positive : 0≤C) : ∀ᶠ k : ℕ in atTop, ∀ ps : Program k,
    C*Real.log ((file ps).length+1) < 12*k := by
  have logLimit : Tendsto (fun k : ℕ=>Real.log (k:ℝ)/(k:ℝ)) atTop (𝓝 0) := by
    have real := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa [Function.comp_def] using real.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have base := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 50000)).add (logLimit.const_mul 2)
  have limit : Tendsto (fun k : ℕ=>C*(Real.log 50000/(k:ℝ)+2*(Real.log k/k))) atTop (𝓝 0) := by
    simpa using base.const_mul C
  filter_upwards [(tendsto_order.mp limit).2 12 (by norm_num),eventually_ge_atTop 1] with k bound hk
  intro ps
  have pk : (0:ℝ)<k := by exact_mod_cast hk
  have length := (geometry ps hk).2.2.2
  have large : (file ps).length+1 ≤ (50000:ℝ)*k^2 := by exact_mod_cast length
  have logs := Real.log_le_log (by positivity) large
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at logs
  have rhs : C*(Real.log 50000+2*Real.log k) < 12*k := by
    apply (div_lt_iff₀ pk).mp
    convert bound using 1
    ring
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by simpa using logs) positive) rhs

end PhysicalPnp.WiringCrossed
