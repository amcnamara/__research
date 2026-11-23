import PhysicalPnp.IsingSignedPatch
import PhysicalPnp.FixedBathWire

/-! Sum every hidden spin of the actual routed signed Ising patch, conditional
on every original patch spin. At fugacity three quarters the two transfer
eigenvalues have ratio 1/7 per physical bond. -/

namespace PhysicalPnp.WarmPatchElimination

open IsingPatchNetwork (Cable Patches Hidden terminal width)
open IsingPatchLayout (len steps fieldEquiv)

set_option synthInstance.maxSize 2048

def z : ℚ := 3/4

def attenuation (e : Cable N) : ℚ := (1/7:ℚ)^(steps e)

def normalizer (e : Cable N) : ℚ := (7/4:ℚ)^(steps e)/2

def right (neg : Cable N → Bool) (a : Patches N) (e : Cable N) : Bool :=
  if neg e then !(terminal a e true) else terminal a e true

def factor (neg : Cable N → Bool) (a : Patches N) (e : Cable N) : ℚ :=
  if terminal a e false = right neg a e then 1+attenuation e else 1-attenuation e

def patchWeight (a : Patches N) : ℚ := z^(∑ i,IsingConsensus.energy (a i))

def baseWeight (a : Patches N) : ℚ := patchWeight a * ∏ e : Cable N,normalizer e

def reference (N : ℕ) : ℚ := ∑ a : Patches N,baseWeight a

theorem patchWeight_pos (a : Patches N) : 0 < patchWeight a := pow_pos (by norm_num [z]) _

theorem attenuation_pos (e : Cable N) : 0 < attenuation e := pow_pos (by norm_num) _

theorem attenuation_lt_one (e : Cable N) : attenuation e < 1 := by
  rw [attenuation,← IsingPatchLayout.steps_eq]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)

theorem normalizer_pos (e : Cable N) : 0 < normalizer e := by unfold normalizer; positivity

theorem baseWeight_pos (a : Patches N) : 0 < baseWeight a :=
  mul_pos (patchWeight_pos a) (Finset.prod_pos (fun e _ => normalizer_pos e))

theorem reference_pos (N : ℕ) : 0 < reference N :=
  Finset.sum_pos (fun _ _ => baseWeight_pos _) Finset.univ_nonempty

private theorem chain (n : ℕ) (l r : Bool) :
    HotChain.partition n l r z = (7/4:ℚ)^(n+1)/2 *
      (if l=r then 1+(1/7:ℚ)^(n+1) else 1-(1/7:ℚ)^(n+1)) := by
  have total := HotChain.total n z
  have gap := HotChain.gap n z
  norm_num [z] at total gap
  have prod : (7/4:ℚ)^(n+1) * (1/7:ℚ)^(n+1) = (1/4:ℚ)^(n+1) := by rw [← mul_pow]; norm_num
  have same : HotChain.partition n false false z = (7/4:ℚ)^(n+1)/2 * (1+(1/7:ℚ)^(n+1)) := by
    unfold z
    linear_combination (total+gap-prod)/2
  have diff : HotChain.partition n true false z = (7/4:ℚ)^(n+1)/2 * (1-(1/7:ℚ)^(n+1)) := by
    unfold z
    linear_combination (total-gap+prod)/2
  cases l <;> cases r
  · exact same
  · exact (FixedBathWire.partition_flip n true false z).trans diff
  · exact diff
  · exact (FixedBathWire.partition_flip n false false z).trans same

theorem wire (neg : Cable N → Bool) (a : Patches N) (e : Cable N) :
    HotChain.partition (len e) (terminal a e false) (right neg a e) z = normalizer e * factor neg a e := by
  simpa only [normalizer,factor,attenuation,IsingPatchLayout.steps_eq] using
    chain (len e) (terminal a e false) (right neg a e)

/-- This factorization includes every hidden configuration of every routed cable. -/
theorem fiber_product (neg : Cable N → Bool) (a : Patches N) :
    (∑ h : Hidden (@len N),z^IsingSignedPatch.physicalEnergy neg (fieldEquiv N (a,h))) =
      patchWeight a * ∏ e,HotChain.partition (len e) (terminal a e false) (right neg a e) z := by
  simp only [IsingSignedPatch.energy_eq,IsingSignedPatch.macroEnergy,pow_add,← Finset.mul_sum,
    patchWeight,HotChain.partition,right,← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fintype.prod_sum (fun (e : Cable N) (s : HotChain.Spins (len e)) =>
    z^HotChain.energy (len e) (terminal a e false) (right neg a e) s)).symm

theorem fiber (neg : Cable N → Bool) (a : Patches N) :
    (∑ h : Hidden (@len N),z^IsingSignedPatch.physicalEnergy neg (fieldEquiv N (a,h))) =
      baseWeight a * ∏ e,factor neg a e := by
  rw [fiber_product]
  simp only [wire,Finset.prod_mul_distrib,baseWeight,mul_assoc]

/-- Any function of the retained patch spins can be read after exact elimination. -/
theorem observable (neg : Cable N → Bool) (f : Patches N → ℚ) :
    (∑ x : IsingPatchLayout.State N, f ((fieldEquiv N).symm x).1 * z^IsingSignedPatch.physicalEnergy neg x) =
      ∑ a, f a * (baseWeight a * ∏ e,factor neg a e) := by
  rw [← (fieldEquiv N).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.symm_apply_apply,← Finset.mul_sum,fiber]

theorem partition (neg : Cable N → Bool) :
    Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z =
      ∑ a : Patches N,baseWeight a * ∏ e,factor neg a e := by
  simpa only [one_mul,Gibbs.partition] using observable neg (fun _ => 1)

theorem reference_eq (N : ℕ) :
    reference N = (Gibbs.partition (IsingConsensus.energy (k:=width N)) z)^N *
      ∏ e : Cable N,normalizer e := by
  rw [reference]
  simp only [baseWeight,← Finset.sum_mul,patchWeight,← Finset.prod_pow_eq_pow_sum]
  congr 1
  simpa [Gibbs.partition] using (Fintype.prod_sum
    (fun (_ : Fin N) (p : IsingConsensus.Patch (width N)) => z ^ IsingConsensus.energy p)).symm

theorem factor_bounds (neg : Cable N → Bool) (a : Patches N) (e : Cable N) :
    1-attenuation e ≤ factor neg a e ∧ factor neg a e ≤ 1+attenuation e := by
  have p := (attenuation_pos e).le
  unfold factor
  split <;> constructor <;> linarith

theorem products (neg : Cable N → Bool) (a : Patches N) :
    (∏ e : Cable N,(1-attenuation e)) ≤ ∏ e,factor neg a e ∧
    (∏ e,factor neg a e) ≤ ∏ e : Cable N,(1+attenuation e) := by
  constructor
  · exact Finset.prod_le_prod (fun (e : Cable N) _ => sub_nonneg.mpr (attenuation_lt_one e).le)
      (fun e _ => (factor_bounds neg a e).1)
  · exact Finset.prod_le_prod (fun (e : Cable N) _ =>
      (sub_nonneg.mpr (attenuation_lt_one e).le).trans (factor_bounds neg a e).1)
      (fun e _ => (factor_bounds neg a e).2)

theorem sandwich (neg : Cable N → Bool) :
    reference N * (∏ e : Cable N,(1-attenuation e)) ≤ Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z ∧
    Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z ≤ reference N * (∏ e : Cable N,(1+attenuation e)) := by
  simp only [partition,reference,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (products neg a).1 (baseWeight_pos a).le),
    Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (products neg a).2 (baseWeight_pos a).le)⟩

end PhysicalPnp.WarmPatchElimination
