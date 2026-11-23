import PhysicalPnp.WarmGaugeCycles
import PhysicalPnp.WarmGaugeCyclesProduct

/-! The whole-lattice warm partition is sign-blind through first order in
the cable attenuations. The relative dependence on arbitrary sign choices
is uniformly quadratic in their total, on the actual verifier wires. -/
namespace PhysicalPnp.WarmGaugeCycles

open WarmPatchElimination (z baseWeight reference attenuation)
open IsingPatchNetwork (Cable Patches)
set_option synthInstance.maxSize 2048

def total (N : ℕ) : ℚ := ∑e : Cable N,attenuation e

theorem total_nonneg (N : ℕ) : 0≤total N := Finset.sum_nonneg (fun _ _=>(WarmPatchElimination.attenuation_pos _).le)

theorem total_scale (N : ℕ) : total N≤(1/8:ℚ)^N := by
  apply le_trans _ (WarmCableScale.total_loss N)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ)
    (fun (e : Cable N) _=>WarmCableScale.attenuation e)

theorem total_small (N : ℕ) : total N≤1/2 := by
  cases N with
  | zero =>
    haveI : IsEmpty (Cable 0) := ⟨fun e=>Fin.elim0 e.1.val.1⟩
    simp [total]
  | succ n =>
    apply (total_scale (n+1)).trans
    have step := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/8)
      (by norm_num) (show 1≤n+1 by omega)
    rw [pow_one] at step
    exact step.trans (by norm_num)

theorem linear_zero (neg : Cable N→Bool) :
    (∑a : Patches N,baseWeight a*(∑e,edgeSign neg a e*attenuation e))=0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simpa only [coefficient,Finset.prod_singleton,Finset.sum_mul,mul_assoc,zero_mul] using
    congrArg (· * attenuation e) (singleton_zero neg e)

private abbrev Z (neg : Cable N→Bool) := Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z

theorem unnormalized (neg : Cable N→Bool) : |Z neg-reference N|≤reference N*(total N)^2 := by
  let h (a : Patches N) (e : Cable N) := edgeSign neg a e*attenuation e
  let R := total N
  have cap (a e) : |h a e|≤attenuation e := by
    simp [h,abs_mul,abs_edgeSign,abs_of_pos (WarmPatchElimination.attenuation_pos e)]
  have prod := product_le_two (Finset.univ : Finset (Cable N)) attenuation
    (fun e=>(WarmPatchElimination.attenuation_pos e).le) (total_small N)
  let remainder (a : Patches N) := (∏e,(1+h a e))-1-∑e,h a e
  have piece (a : Patches N) : |remainder a|≤R^2 := by
    have err := product_remainder Finset.univ (h a) attenuation (cap a)
    change |remainder a|≤R^2/2*(∏e : Cable N,(1+attenuation e)) at err
    exact err.trans (by nlinarith only [mul_le_mul_of_nonneg_left prod (sq_nonneg R)])
  have partition : Z neg=∑a : Patches N,baseWeight a*(∏e,(1+h a e)) := by simp only [Z,WarmPatchElimination.partition,factor_eq,h]
  have canceled : Z neg-reference N=∑a : Patches N,baseWeight a*remainder a := by
    simp only [partition,remainder,mul_sub,mul_one,Finset.sum_sub_distrib,h,linear_zero,sub_zero,reference]
  rw [canceled]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [reference,Finset.sum_mul]
  exact Finset.sum_le_sum (fun a _=>by rw [abs_mul,abs_of_pos (WarmPatchElimination.baseWeight_pos a)]
                                       exact mul_le_mul_of_nonneg_left (piece a) (WarmPatchElimination.baseWeight_pos a).le)

theorem common (neg : Cable N→Bool) :
    |Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z/reference N-1|≤(total N)^2 := by
  have positive := WarmPatchElimination.reference_pos N
  rw [←div_self positive.ne',←sub_div,abs_div,abs_of_pos positive,div_le_iff₀ positive,mul_comm]
  exact unnormalized neg

/-- Arbitrary sign changes on arbitrary numbers of cables. -/
theorem all_signings (a b : Cable N→Bool) :
    |Gibbs.partition (IsingSignedPatch.physicalEnergy a) z-Gibbs.partition (IsingSignedPatch.physicalEnergy b) z|/reference N≤2*(total N)^2 := by
  rw [div_le_iff₀ (WarmPatchElimination.reference_pos N)]
  have hi := unnormalized a
  have lo := unnormalized b
  rw [abs_sub_comm] at lo
  exact (abs_sub_le (Z a) (reference N) (Z b)).trans (by linarith only [hi,lo])

theorem order_scale (a b : Cable N→Bool) :
    |Gibbs.partition (IsingSignedPatch.physicalEnergy a) z-Gibbs.partition (IsingSignedPatch.physicalEnergy b) z|/reference N≤2*(1/64:ℚ)^N := by
  apply (all_signings a b).trans
  have sq := pow_le_pow_left₀ (total_nonneg N) (total_scale N) 2
  rw [show ((1/8:ℚ)^N)^2=(1/64:ℚ)^N by rw [pow_two,←mul_pow]; norm_num] at sq
  exact mul_le_mul_of_nonneg_left sq (by norm_num)

end PhysicalPnp.WarmGaugeCycles
