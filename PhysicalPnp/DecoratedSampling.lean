import PhysicalPnp.ChainDecoration
import PhysicalPnp.FixedBathSampler

/-! Sample the visible state first, then each auxiliary path conditional on its endpoints. -/

namespace PhysicalPnp.DecoratedSampling

open ChainDecoration
open scoped BigOperators

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def mass {S : Type*} [Fintype S] (energy : S → ℕ) (z : ℚ) (s : S) :=
  z^(energy s)/Gibbs.partition energy z

def effective (n : ℕ) := HotReadout.fugacity (FixedBathWire.radix n)

theorem effective_pos (n : ℕ) : 0 < effective n := by
  have h := FixedBathWire.radix_gt n
  unfold effective HotReadout.fugacity
  exact div_pos (by exact_mod_cast (show 0<FixedBathWire.radix n-1 by omega))
    (by exact_mod_cast (show 0<FixedBathWire.radix n by omega))

/-- The full normalized Gibbs law factors pointwise into the visible marginal
and a product of the individually normalized conditional chain laws. -/
theorem micro_law (n : ℕ) (bad : A → I → Bool) (a : A) (x : Aux I n) :
    mass (decoratedEnergy n bad) (1/2) (a,x) =
      mass (baseEnergy bad) (effective n) a *
        ∏ i, mass (HotChain.energy n (bad a i) false) (1/2) (x i) := by
  letI : Nonempty A := ⟨a⟩
  have den : (∏ i, Gibbs.partition (HotChain.energy n (bad a i) false) (1/2)) =
      FixedBathWire.scale n ^ Fintype.card I * effective n ^ baseEnergy bad a :=
    (hidden_product n bad a (1/2)).symm.trans (hidden_weight n bad a)
  have num : (∏ i, (1/2:ℚ)^HotChain.energy n (bad a i) false (x i)) =
      (1/2:ℚ)^decoratedEnergy n bad (a,x) := Finset.prod_pow_eq_pow_sum ..
  simp only [mass,Finset.prod_div_distrib,den,num,partition_eq]
  rw [← effective]
  have sc := (FixedBathWire.scale_pos n).ne'
  have z := (effective_pos n).ne'
  have norm := (Gibbs.partition_pos (baseEnergy bad) (effective_pos n)).ne'
  field_simp [sc,z,norm]
  ring

def flatRate (n : ℕ) (bad : A → I → Bool) :=
  HotSampling.uniform (fun s : A × Aux I n => (1/2:ℚ)^decoratedEnergy n bad s)

def macroRate (n : ℕ) (bad : A → I → Bool) := HotSampling.rate (baseEnergy bad) (FixedBathWire.radix n)

/-- Acceptance probability when every visible and hidden state is proposed uniformly
and then accepted with probability two to the negative microscopic energy. -/
theorem flat_rate_eq (n : ℕ) (bad : A → I → Bool) :
    flatRate n bad = (FixedBathWire.scale n/(2:ℚ)^n)^Fintype.card I * macroRate n bad := by
  change Gibbs.partition (decoratedEnergy n bad) (1/2) / (Fintype.card (A × Aux I n) : ℚ) =
    _ * (Gibbs.partition (baseEnergy bad) (effective n)/(Fintype.card A:ℚ))
  rw [partition_eq,Fintype.card_prod,aux_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,div_pow]
  rw [← effective]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Each chain suppresses flat-proposal acceptance by at least the displayed exponential factor. -/
theorem single_chain_le (n : ℕ) : FixedBathWire.scale n/(2:ℚ)^n ≤ (3/4:ℚ)^n := by
  have radix : (2:ℚ)*(FixedBathWire.radix n:ℚ) = 3^(n+1)+1 := by exact_mod_cast FixedBathWire.twice_radix n
  rw [pow_succ] at radix
  have lower : (1:ℚ) ≤ 3^n := one_le_pow₀ (by norm_num)
  have upper : (FixedBathWire.radix n:ℚ) ≤ 2*(3:ℚ)^n := by linarith
  rw [FixedBathWire.scale_exact,pow_succ,div_div,div_pow]
  have same : (4:ℚ)^n = 2^n*2^n := by rw [← mul_pow]; norm_num
  rw [same]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right upper (show 0 ≤ (2:ℚ)^n*2^n by positivity)]

variable [Nonempty A]

theorem flat_rate_le (n : ℕ) (bad : A → I → Bool) :
    flatRate n bad ≤ (3/4:ℚ)^(n*Fintype.card I) := by
  rw [flat_rate_eq,pow_mul]
  have rate := (HotSampling.rate_mem (baseEnergy bad) (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n))).2
  have pos : 0 ≤ FixedBathWire.scale n/(2:ℚ)^n := div_nonneg (FixedBathWire.scale_pos n).le (by positivity)
  exact (mul_le_of_le_one_right (pow_nonneg pos _) rate).trans (pow_le_pow_left₀ pos (single_chain_le n) _)

theorem flat_wait_lower (n : ℕ) (bad : A → I → Bool) :
    (4/3:ℚ)^(n*Fintype.card I) ≤ 1/flatRate n bad := by
  have pos : 0<flatRate n bad :=
    div_pos (Gibbs.partition_pos (decoratedEnergy n bad) (by norm_num)) (by exact_mod_cast Fintype.card_pos)
  have h := one_div_le_one_div_of_le pos (flat_rate_le n bad)
  simpa only [one_div,← inv_pow,show (3/4:ℚ)⁻¹=4/3 by norm_num] using h

omit [DecidableEq I] in
theorem macro_miss_le (n : ℕ) (bad : A → I → Bool) :
    1-macroRate n bad ≤ (Fintype.card I:ℚ)/FixedBathWire.radix n :=
  HotSampling.miss_le (baseEnergy bad) (fun a => (base_eq_card bad a).le.trans (Finset.card_le_univ _))
    (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n))

omit [DecidableEq I] in
theorem macro_half (n : ℕ) (bad : A → I → Bool) (large : 2*Fintype.card I ≤ FixedBathWire.radix n) :
    1/2 ≤ macroRate n bad := by
  have pos : (0:ℚ)<FixedBathWire.radix n := by exact_mod_cast (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n))
  have err := macro_miss_le n bad
  have bound : (Fintype.card I:ℚ)/FixedBathWire.radix n ≤ 1/2 := by
    apply (div_le_div_iff₀ pos (by norm_num)).mpr
    simpa only [mul_comm,one_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] using
      (show (2:ℚ)*(Fintype.card I:ℚ) ≤ FixedBathWire.radix n by exact_mod_cast large)
  linarith only [bound,err]

private def point {S : Type*} [DecidableEq S] (s : S) (x : S) : ℚ := if x=s then 1 else 0

def pathPoint (n : ℕ) (left : Bool) (x : HotChain.Spins n) :=
  HotSampling.uniform (fun u => FixedBathSampler.score (point x) (FixedBathSampler.draw n left false u)) /
    FixedBathSampler.accept n left false

theorem path_law (n : ℕ) (left : Bool) (x : HotChain.Spins n) :
    pathPoint n left x=mass (HotChain.energy n left false) (1/2) x := by
  rw [pathPoint,FixedBathSampler.accepted_law]
  simp [point,mass,mul_ite]

/-- A visible-state proposal draws its state uniformly and accepts with the finite
ticket comparison for the effective interaction. This is its accepted point law. -/
def macroPoint [DecidableEq A] (n : ℕ) (bad : A → I → Bool) (a : A) :=
  let q := FixedBathWire.radix n
  let c := Fintype.card I
  HotSampling.uniform (fun s => HotSampling.uniform (fun u : Fin (q^c) =>
    if HotSampling.hit (baseEnergy bad) c q s u then point a s else 0)) / macroRate n bad

omit [DecidableEq I] in
theorem macro_law [DecidableEq A] (n : ℕ) (bad : A → I → Bool) (a : A) :
    macroPoint n bad a=mass (baseEnergy bad) (effective n) a := by
  have bound (s : A) : baseEnergy bad s ≤ Fintype.card I :=
    (base_eq_card bad s).le.trans (Finset.card_le_univ _)
  have pos : 0<macroRate n bad :=
    div_pos (Gibbs.partition_pos (baseEnergy bad) (effective_pos n)) (by exact_mod_cast Fintype.card_pos)
  rw [macroPoint,HotSampling.trial _ bound (FixedBathWire.radix_gt n)]
  simp only [mul_zero,add_zero]
  change macroRate n bad * _ / macroRate n bad = _
  rw [mul_div_cancel_left₀ _ pos.ne']
  simp [HotSampling.thermal,effective,mass,point,mul_ite]

/-- Pointwise output law when the accepted visible state is sampled first and each
auxiliary chain is independently sampled conditional on that state's test outcome. -/
theorem sampled_law [DecidableEq A] (n : ℕ) (bad : A → I → Bool) (a : A) (x : Aux I n) :
    macroPoint n bad a * ∏ i, pathPoint n (bad a i) (x i) =
      mass (decoratedEnergy n bad) (1/2) (a,x) := by
  simp only [macro_law,path_law]
  exact (micro_law n bad a x).symm

/-- Equality also holds for any observation of a full configuration. -/
theorem sampled_observable [DecidableEq A] (n : ℕ) (bad : A → I → Bool) (g : A × Aux I n → ℚ) :
    (∑ a, macroPoint n bad a * ∑ x, (∏ i, pathPoint n (bad a i) (x i)) * g (a,x)) =
      ∑ s, mass (decoratedEnergy n bad) (1/2) s * g s := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum,← mul_assoc,sampled_law]

omit [DecidableEq I] [Fintype A] [Nonempty A] in
theorem conditional_retry_budget (n : ℕ) (bad : A → I → Bool) (a : A) :
    (∑ i, 1 / FixedBathSampler.accept n (bad a i) false) ≤ 3*Fintype.card I := by
  calc
    _ ≤ ∑ _ : I, (3:ℚ) := Finset.sum_le_sum fun i _ => by
      have lower := (FixedBathSampler.acceptance_band n (bad a i) false).1
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : 0<(1/3:ℚ)) lower)).mpr
      linarith only [lower]
    _ = _ := by simp [mul_comm]

omit [DecidableEq I] in
/-- With each stage capped at r independent proposals, the sum of expected
proposal counts is at most two for the visible state and three per conditional path. -/
theorem capped_budget (n r : ℕ) (bad : A → I → Bool) (a : A) (large : 2*Fintype.card I ≤ FixedBathWire.radix n) :
    HotSampling.attempts (macroRate n bad) r +
      (∑ i, HotSampling.attempts (FixedBathSampler.accept n (bad a i) false) r) ≤ 2+3*Fintype.card I := by
  have half := macro_half n bad large
  have nonneg : 0 ≤ 1-macroRate n bad :=
    sub_nonneg.mpr (HotSampling.rate_mem _ (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n))).2
  have visible : HotSampling.attempts (macroRate n bad) r ≤ 2 := by
    induction r with
    | zero => norm_num [HotSampling.attempts]
    | succ r ih =>
      rw [HotSampling.attempts]
      linarith only [mul_le_mul_of_nonneg_left ih nonneg,half]
  have hidden := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => FixedBathSampler.attempts_le_three n r (bad a i) false)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card I : ℚ) 3] using
    add_le_add visible hidden

omit [DecidableEq I] in
/-- The sum of the stagewise rejection tails at a common retry cap. -/
theorem stage_failure_sum (n r : ℕ) (bad : A → I → Bool) (a : A)
    (large : 2*Fintype.card I ≤ FixedBathWire.radix n) :
    (1-macroRate n bad)^r + (∑ i, (1-FixedBathSampler.accept n (bad a i) false)^r) ≤
      (1/2:ℚ)^r+Fintype.card I*(2/3:ℚ)^r := by
  have half := macro_half n bad large
  have rate := HotSampling.rate_mem (baseEnergy bad) (Nat.zero_lt_of_lt (FixedBathWire.radix_gt n))
  change macroRate n bad ∈ _ at rate
  have visible : (1-macroRate n bad)^r ≤ (1/2:ℚ)^r :=
    pow_le_pow_left₀ (sub_nonneg.mpr rate.2) (by linarith only [half]) r
  have path (i : I) : (1-FixedBathSampler.accept n (bad a i) false)^r ≤ (2/3:ℚ)^r := by
    have ⟨lo,hi⟩ := FixedBathSampler.acceptance_band n (bad a i) false
    exact pow_le_pow_left₀ (by linarith only [hi]) (by linarith only [lo]) r
  have hidden := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => path i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using add_le_add visible hidden

/-- Flat rejection loses exponentially even when every visible test accepts identically. -/
theorem trivial_control (I : Type*) [Fintype I] [DecidableEq I] :
    let bad := fun (_ : Unit) (_ : I) => false
    flatRate 2 bad = (7/16:ℚ)^Fintype.card I ∧ macroRate 2 bad=1 := by
  let bad := fun (_ : Unit) (_ : I) => false
  have yes : macroRate 2 bad=1 := by simp [macroRate,HotSampling.rate,HotSampling.uniform,baseEnergy,bad]
  change flatRate 2 bad = _ ∧ macroRate 2 bad=1
  rw [flat_rate_eq,yes,FixedBathWire.scale_exact]
  norm_num [FixedBathWire.radix]

end PhysicalPnp.DecoratedSampling
