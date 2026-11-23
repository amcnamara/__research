import PhysicalPnp.GibbsLastUpdate
import PhysicalPnp.GibbsPatterns

/-! Two-outcome coordinates for the actual heat-bath kernel. At fugacity one
half, any unit-bond patch of spin degree at most four permits either output
sign with conditional probability at least one seventeenth. -/
namespace PhysicalPnp.GibbsHeatCoins

open GibbsLastUpdate (Coins Spins one)
open private stay move from PhysicalPnp.GibbsSingleSpin
noncomputable section

variable {V : Type*} [DecidableEq V]

def coins (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) : Coins V where
  prob i x b := z^(E (Function.update x i b)) /
    (z^(E (Function.update x i false))+z^(E (Function.update x i true)))
  nonneg _ _ _ := by positivity
  normalized i x := by
    rw [Fintype.sum_bool,div_add_div_same,add_comm]
    exact div_self (by positivity)

private theorem negate (i : V) (x : Spins V) :
    Function.update x i (!(x i))=GibbsSingleSpin.flip i x := by
  funext v; by_cases eq : v=i <;> simp [GibbsSingleSpin.flip,Function.update_apply,eq]

theorem one_eq [Fintype V] (E : Spins V → ℕ) {z : ℝ} (positive : 0<z) (i : V) (f : Spins V → ℝ) (x : Spins V) :
    one (coins E positive) i f x=GibbsBarrier.average (GibbsSingleSpin.site E positive i) f x := by
  have base : GibbsBarrier.average (GibbsSingleSpin.site E positive i) f x =
      (z^(E x)/(z^(E x)+z^(E (GibbsSingleSpin.flip i x))))*f x +
      (z^(E (GibbsSingleSpin.flip i x))/(z^(E x)+z^(E (GibbsSingleSpin.flip i x))))*f (GibbsSingleSpin.flip i x) := by
    simp only [GibbsBarrier.average,GibbsSingleSpin.site,GibbsSingleSpin.heatBath,stay,move,add_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [base]
  have same := Function.update_eq_self (f:=x) (a:=i)
  have opp := negate i x
  cases val : x i <;> rw [val] at same opp <;>
    simp only [Bool.not_false,Bool.not_true] at opp <;> simp [one,coins,Fintype.sum_bool,same,opp,add_comm]

theorem conditional (E : Spins V → ℕ) (D : ℕ)
    (cap : ∀ i b x,E (Function.update x i b)≤E x+D) (i : V) (x : Spins V) (b : Bool) :
    1/(1+2^D : ℝ) ≤ (coins E (z:=1/2) (by norm_num)).prob i x b := by
  let a := E (Function.update x i b)
  let c := E (Function.update x i (!b))
  have order : a≤c+D := by simpa [a,c] using cap i b (Function.update x i (!b))
  have power := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) order
  have expand : (1/2:ℝ)^c ≤2^D*(1/2:ℝ)^a := by
    have h := mul_le_mul_of_nonneg_left power (by positivity : (0:ℝ)≤2^D)
    rw [pow_add] at h
    calc
      _ = 2^D*((1/2:ℝ)^c*(1/2)^D) := by
        rw [mul_left_comm _ ((1/2:ℝ)^c),← mul_pow]; norm_num
      _ ≤ _ := h
  have ratio : (coins E (z:=1/2) (by norm_num)).prob i x b=(1/2:ℝ)^a/((1/2:ℝ)^a+(1/2:ℝ)^c) := by
    cases b <;> simp [coins,a,c,add_comm]
  rw [ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [expand]

def patch (neg : IsingPatchNetwork.Cable N → Bool) :=
  coins (IsingSignedPatch.physicalEnergy neg) (z:=1/2) (by norm_num)

theorem patch_minor (neg : IsingPatchNetwork.Cable N → Bool) (i : IsingPatchLayout.Spin N)
    (x : IsingPatchLayout.State N) (b : Bool) : 1/17 ≤ (patch neg).prob i x b := by
  have h := conditional (IsingSignedPatch.physicalEnergy neg) 4 (GibbsPatterns.update_patch neg) i x b
  norm_num at h
  exact h

end
end PhysicalPnp.GibbsHeatCoins
