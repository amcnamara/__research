import PhysicalPnp.DetectorPlacementDrivenJointBits
import PhysicalPnp.DetectorPlacementEnvironmentRaw

/-! The same serialized unique-model files admit a checked public witness and
a joint memory-temperature lower bound for the detector. Raw length includes
every name and framing bit. -/
namespace PhysicalPnp.DetectorPlacement.DrivenJoint

open Std.Sat Cooling Neighborhood
open GatewayRaw (Instance)
open EnvironmentRaw (allowance)
open Kinetics (file)
open private work_volume from PhysicalPnp.DetectorPlacementEnvironmentRaw
open private boundary_count from PhysicalPnp.DetectorPlacementLocality

noncomputable section
variable {A : Type*} [Fintype A] {F : CNF (Fin n)}

/-- Exact two-toggle boundary for 100 logical variables and 202 physical sites. -/
theorem hundred_boundary (z : Pattern 100) : (punctured z 2).card=20503 := by
  rw [punctured_card,show Fintype.card (Site 100)=202 by simp [Site]]
  norm_num [Finset.sum_range_succ,Nat.choose_two_right]

theorem hundred_capacity (R : Run F A b 2) (dim : n=100)
    (unique : (ClauseFrontierForest.models F).card=1) (time : R.t≤1000000) (half : 1/2≤R.hit) :
    (2:ℝ)^99/20503000000 ≤ (2:ℝ)^b*Real.exp R.charge := by
  subst n
  obtain ⟨z,one⟩:=Finset.card_eq_one.mp ((ground_size F).trans unique)
  have paid := (half.trans (R.bound z one))
  rw [hundred_boundary] at paid
  have scaled : (1/2:ℝ)*2^100 ≤ (2:ℝ)^b*(R.t:ℝ)*20503*Real.exp R.charge := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^100)).mp
    apply paid.trans_eq; push_cast; ring
  have runtime : (R.t:ℝ)≤1000000 := by exact_mod_cast time
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    (2:ℝ)^99 = (1/2:ℝ)*2^100 := by norm_num
    _ ≤ _ := scaled
    _ ≤ (2:ℝ)^b*1000000*20503*Real.exp R.charge := by gcongr
    _ = _ := by ring

/-- If v dyadic units bound the continuous drive, at least 65 combined units
are needed. This is a necessary resource inequality at fixed horizon. -/
theorem hundred_bits (R : Run F A b 2) (dim : n=100)
    (unique : (ClauseFrontierForest.models F).card=1) (time : R.t≤1000000) (half : 1/2≤R.hit)
    (v : ℕ) (drive : R.charge≤v*Real.log 2) : 65≤b+v := by
  have power : Real.exp R.charge≤(2:ℝ)^v := by
    rw [←Real.exp_log (by positivity : (0:ℝ)<2^v),Real.exp_le_exp,Real.log_pow]
    exact drive
  have paid : (2:ℝ)^99/20503000000≤(2:ℝ)^(b+v) :=
    (hundred_capacity R dim unique time half).trans ((mul_le_mul_of_nonneg_left power (by positivity)).trans_eq
      (pow_add _ _ _).symm)
  by_contra! low
  have small := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show b+v≤64 by omega)
  exact (by norm_num : ¬(2:ℝ)^99/20503000000≤2^64) (paid.trans small)

/-- The positive phase and the native-witness benchmark are attached to the
actual 100-variable instance, retaining an arbitrary finite thermal register. -/
theorem hundred_file : ∃p, Instance 95 p ∧ ∀ (b : ℕ) (R : Run p.formula A b 2),
    R.t≤1000000 → 1/2≤R.hit → (2:ℝ)^99/20503000000≤(2:ℝ)^b*Real.exp R.charge := by
  obtain ⟨p,I⟩:=GatewayRaw.instance_exists 95
  exact ⟨p,I,fun _ R=>hundred_capacity R I.dimension I.unique⟩

private theorem volume_bound (z : Pattern n) (r d t L : ℕ) (names : n≤L) (time : t≤2^d*(L+1)^d) :
    t*(punctured z r).card ≤ 2^(allowance 0 d r L) := by
  let l := (L+1).size
  calc
    _ ≤ t*(2*n+3)^r := Nat.mul_le_mul_left _ (boundary_count z r)
    _ ≤ 2^(d+2*r)*(L+1)^(d+r) := work_volume n L r d t names time
    _ ≤ 2^(d+2*r)*(2^l)^(d+r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
    _ = _ := by simp [allowance,l,pow_add,pow_mul]

/-- Continuous tradeoff in base-two units. There is no rounding of the
positive variation, including when the change is smaller than one bit. -/
theorem Run.raw_cost (R : Run F A b r) (unique : (ClauseFrontierForest.models F).card=1)
    (a d L : ℕ) (names : n≤L) (time : R.t≤2^d*(L+1)^d) (success : 1/(2:ℝ)^a≤R.hit) :
    (n:ℝ) ≤ b + (allowance a d r L:ℝ) + R.charge/Real.log 2 := by
  obtain ⟨z,one⟩:=Finset.card_eq_one.mp ((ground_size F).trans unique)
  have req:=R.necessary z one _ (by positivity : (0:ℝ)<1/2^a) success
  rw [one_div,Real.log_inv,Real.log_pow] at req
  let V:=R.t*(punctured z r).card
  have vol : (V:ℝ)≤(2:ℝ)^(allowance 0 d r L) := by exact_mod_cast volume_bound z r d R.t L names time
  have log2pos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logV : Real.log (V:ℝ) ≤ (allowance 0 d r L:ℝ)*Real.log 2 := by
    by_cases zero : V=0
    · simp only [zero,Nat.cast_zero,Real.log_zero]; positivity
    · have pos : 0<(V:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      simpa only [Real.log_pow] using Real.log_le_log pos vol
  have budgets : (allowance a d r L:ℝ)=(a:ℝ)+(allowance 0 d r L:ℝ) := by
    simp [allowance]; ring
  change n*Real.log 2+-((a:ℝ)*Real.log 2)-Real.log (V:ℝ)≤(b:ℝ)*Real.log 2+R.charge at req
  apply le_of_mul_le_mul_right _ log2pos
  rw [add_mul,div_mul_cancel₀ _ log2pos.ne',budgets]
  nlinarith only [req,logV]

/-- At any fixed polynomial deadline on the full binary file and fixed update
radius, the unprovided information is at most logarithmic in file length
after the positive inverse-temperature variation is converted to bits. -/
theorem raw_polynomial (a r : ℕ) (clock : Polynomial ℕ) : ∃d : ℕ,∀k : ℕ,
    ∃p, Instance k p ∧ ∀ (b : ℕ) (R : Run p.formula A b r),
      R.t≤clock.eval (file k).length → 1/(2:ℝ)^a≤R.hit →
      ((k+5:ℕ):ℝ) ≤ b + (allowance a d r (file k).length:ℝ) + R.charge/Real.log 2 := by
  obtain ⟨d,cap⟩:=GatewayRaw.clock_majorant clock
  refine ⟨d,?_⟩; intro k
  obtain ⟨p,I⟩:=GatewayRaw.instance_exists k
  refine ⟨p,I,?_⟩
  intro b R time success
  have h:=R.raw_cost I.unique a d (file k).length (I.dimension ▸ (GatewayRaw.original_length k).1)
    (time.trans (cap _)) success
  simpa only [I.dimension] using h

end
end PhysicalPnp.DetectorPlacement.DrivenJoint
