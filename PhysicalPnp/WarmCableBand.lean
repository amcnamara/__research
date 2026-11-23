import PhysicalPnp.WarmPatchElimination
import PhysicalPnp.WarmCableScale

/-! The same sign-independent equilibrium weight approximates each routed
verifier patch fiber. The signs and the retained patch assignment are arbitrary. -/

namespace PhysicalPnp.WarmCableBand

open IsingPatchNetwork (Cable Patches)
open WarmPatchElimination (factor reference)

theorem pointwise (negative : Cable N → Bool) (a : Patches N) (hN : 0 < N) :
    let R := 1+(1/2:ℚ)^N
    1 ≤ R*(∏ e, factor negative a e) ∧ (∏ e, factor negative a e) ≤ R := by
  let M := Fintype.card (Cable N)
  let u := WarmCableScale.loss N
  let ε := (1/2:ℚ)^N
  let R := 1+ε
  let P := ∏ e, factor negative a e
  have un : 0 ≤ u := by dsimp [u,WarmCableScale.loss]; positivity
  have u1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have en : 0 ≤ ε := by dsimp [ε]; positivity
  have e1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have rn : 0 ≤ R := by dsimp [R]; positivity
  have fband (e : Cable N) : 1-u ≤ factor negative a e ∧ factor negative a e ≤ 1+u := by
    obtain ⟨lo,hi⟩ := WarmPatchElimination.factor_bounds negative a e
    have size : WarmPatchElimination.attenuation e ≤ u := WarmCableScale.attenuation e
    constructor <;> linarith only [lo,hi,size]
  have fp (e : Cable N) : 0 ≤ factor negative a e := (sub_nonneg.mpr u1).trans (fband e).1
  have pp : 0 ≤ P := Finset.prod_nonneg (fun e _ => fp e)
  have low : (1-u)^M ≤ P := by
    simpa [P,M] using Finset.prod_le_prod (s := Finset.univ) (fun (_ : Cable N) _ => sub_nonneg.mpr u1)
      (fun e _ => (fband e).1)
  have high : (1-u)^M * P ≤ 1 := by
    have bound (e : Cable N) : (1-u)*factor negative a e ≤ 1 :=
      (mul_le_mul_of_nonneg_left (fband e).2 (sub_nonneg.mpr u1)).trans (by nlinarith only [sq_nonneg u])
    simpa [P,M,Finset.prod_mul_distrib] using Finset.prod_le_prod (s := Finset.univ)
      (fun e _ => mul_nonneg (sub_nonneg.mpr u1) (fp e)) (fun e _ => bound e)
  have budget : (M:ℚ)*u ≤ ε/2 := WarmCableScale.half_allowance N hN
  have bern := one_add_mul_le_pow (a := -u) (by linarith only [u1]) M
  have floor : 1-ε/2 ≤ (1-u)^M := by
    simp only [mul_neg,← sub_eq_add_neg] at bern
    linarith only [bern,budget]
  have ok : 1 ≤ R*(1-u)^M := calc
    1 ≤ R*(1-ε/2) := by dsimp [R]; nlinarith only [mul_nonneg en (sub_nonneg.mpr e1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left floor rn
  refine ⟨ok.trans (mul_le_mul_of_nonneg_left low rn),?_⟩
  change P ≤ R
  have left := mul_le_mul_of_nonneg_right ok pp
  have right := mul_le_mul_of_nonneg_left high rn
  linarith only [left,right]

theorem sign_blind (negative : Cable N → Bool) (hN : 0 < N) :
    let R := 1+(1/2:ℚ)^N
    let Z := Gibbs.partition (IsingSignedPatch.physicalEnergy negative) WarmPatchElimination.z
    reference N ≤ R*Z ∧ Z ≤ R*reference N := by
  rw [WarmPatchElimination.partition]
  dsimp only
  unfold reference
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    have h := mul_le_mul_of_nonneg_left (pointwise negative a hN).1 (WarmPatchElimination.baseWeight_pos a).le
    simpa only [mul_one,mul_left_comm (WarmPatchElimination.baseWeight a)] using h
  · apply Finset.sum_le_sum
    intro a _
    simpa only [mul_comm (1+(1/2:ℚ)^N)] using
      mul_le_mul_of_nonneg_left (pointwise negative a hN).2 (WarmPatchElimination.baseWeight_pos a).le

end PhysicalPnp.WarmCableBand
