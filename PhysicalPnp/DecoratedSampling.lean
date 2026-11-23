import PhysicalPnp.ChainDecoration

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

end PhysicalPnp.DecoratedSampling
