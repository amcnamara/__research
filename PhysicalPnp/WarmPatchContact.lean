import PhysicalPnp.WarmPatchObservations
import PhysicalPnp.WarmCableScale

/-! Observe the two actual endpoints of the final bond on one private cable.
Changing its sign changes one unit cost. The partition ratio under this change
determines its microscopic agreement probability, including for posterior laws
conditioned on arbitrary patch information. -/

namespace PhysicalPnp.WarmPatchContact

open IsingPatchNetwork (Cable Patches)
open IsingPatchLayout (Bond State len ends fieldEquiv)
open WarmPatchElimination (z attenuation factor)
open WarmPatchObservations (mass microscopic_mass)

set_option synthInstance.maxSize 2048

def bond (e : Cable N) : Bond N := .inr (.inr ⟨e,Fin.last (len e)⟩)

def agreeing (e : Cable N) (x : State N) := x (ends (bond e)).1 = x (ends (bond e)).2

instance (e : Cable N) (x : State N) : Decidable (agreeing e x) := inferInstanceAs (Decidable (_ = _))

def flip (neg : Cable N → Bool) (e : Cable N) := Function.update neg e (!(neg e))

def rest (neg : Cable N → Bool) (e : Cable N) (x : State N) : ℕ :=
  ∑ j ∈ Finset.univ.erase (bond e),IsingSignedPatch.bondCost neg x j

private theorem elsewhere (neg : Cable N → Bool) (e : Cable N) (j : Bond N) (different : j≠bond e) :
    IsingSignedPatch.negative (flip neg e) j = IsingSignedPatch.negative neg j := by
  rcases j with h | v | ⟨c,i⟩
  · rfl
  · rfl
  · by_cases ce : c=e
    · subst c
      have h : i.val ≠ len e := fun hi => different (by have last : i=Fin.last (len e) := Fin.ext hi; rw [last]; rfl)
      simp [IsingSignedPatch.negative,h]
    · simp [IsingSignedPatch.negative,flip,Function.update_of_ne ce]

private theorem rest_flip (neg : Cable N → Bool) (e : Cable N) (x : State N) :
    rest (flip neg e) e x = rest neg e x := by
  apply Finset.sum_congr rfl
  intro j hj
  change IsingSignedPatch.edgeCost _ _ _ = IsingSignedPatch.edgeCost _ _ _
  rw [elsewhere neg e j (Finset.mem_erase.mp hj).1]

theorem energy_split (neg : Cable N → Bool) (e : Cable N) (x : State N) :
    IsingSignedPatch.physicalEnergy neg x = rest neg e x +
      IsingSignedPatch.edgeCost (neg e) (x (ends (bond e)).1) (x (ends (bond e)).2) := by
  rw [IsingSignedPatch.physicalEnergy,← Finset.sum_erase_add _ _ (Finset.mem_univ (bond e))]
  simp only [rest,IsingSignedPatch.bondCost,bond,IsingSignedPatch.negative,Fin.val_last,if_true]

def coefficient (s : Bool) : ℚ := if s then -(z^2) else 1

def switchedCoefficient (s : Bool) : ℚ := if s then z else -z

private theorem edge_identity (s a b : Bool) : (1-z^2) *
    (if a=b then z^IsingSignedPatch.edgeCost s a b else 0) =
    coefficient s*z^IsingSignedPatch.edgeCost s a b +
    switchedCoefficient s*z^IsingSignedPatch.edgeCost (!s) a b := by
  cases s <;> cases a <;> cases b <;> norm_num [IsingSignedPatch.edgeCost,HotChain.mismatch,coefficient,switchedCoefficient,z]

theorem weight_identity (neg : Cable N → Bool) (e : Cable N) (x : State N) :
    (1-z^2)*(if agreeing e x then z^IsingSignedPatch.physicalEnergy neg x else 0) =
    coefficient (neg e)*z^IsingSignedPatch.physicalEnergy neg x +
    switchedCoefficient (neg e)*z^IsingSignedPatch.physicalEnergy (flip neg e) x := by
  rw [energy_split,energy_split (flip neg e),rest_flip]
  simp only [flip,Function.update_self,pow_add]
  have eq := congrArg (z^rest neg e x * ·) (edge_identity (neg e) (x (ends (bond e)).1) (x (ends (bond e)).2))
  unfold agreeing
  dsimp only at eq
  split_ifs at eq ⊢ <;> linear_combination eq

def contactMass (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ) : ℚ :=
  ∑ x : State N,w ((fieldEquiv N).symm x).1 *
    (if agreeing e x then z^IsingSignedPatch.physicalEnergy neg x else 0)

def read (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ) : ℚ :=
  contactMass neg e w / mass neg w

theorem mass_identity (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ) :
    (1-z^2)*contactMass neg e w =
      coefficient (neg e)*mass neg w + switchedCoefficient (neg e)*mass (flip neg e) w := by
  rw [contactMass,microscopic_mass,microscopic_mass,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  linear_combination w ((fieldEquiv N).symm x).1 * weight_identity neg e x

theorem cable_small (e : Cable N) : attenuation e ≤ 1/2401 := by
  have lengths := WarmCableScale.cable_length e
  have order : e.1.val.1.val<e.1.val.2.val := e.1.property
  have bound := e.1.val.2.isLt
  calc
    _ ≤ (1/7:ℚ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

theorem factor_flip (neg : Cable N → Bool) (e : Cable N) (a : Patches N) :
    factor (flip neg e) a e ≤ (193/192:ℚ)*factor neg a e := by
  linarith only [(WarmPatchElimination.factor_bounds (flip neg e) a e).2,
    (WarmPatchElimination.factor_bounds neg a e).1,cable_small e]

private theorem factor_other (neg : Cable N → Bool) (e i : Cable N) (a : Patches N) (h : i≠e) :
    factor (flip neg e) a i = factor neg a i := by
  simp only [factor,WarmPatchElimination.right,flip,Function.update_of_ne h]

theorem product_flip (neg : Cable N → Bool) (e : Cable N) (a : Patches N) :
    (∏ i,factor (flip neg e) a i) ≤ (193/192:ℚ)*(∏ i,factor neg a i) := by
  let common := ∏ i ∈ Finset.univ.erase e,factor neg a i
  have same : (∏ i ∈ Finset.univ.erase e,factor (flip neg e) a i) = common :=
    Finset.prod_congr rfl (fun i h => factor_other neg e i a (Finset.mem_erase.mp h).1)
  have c0 : 0≤common := Finset.prod_nonneg fun i _ =>
    (sub_nonneg.mpr (WarmPatchElimination.attenuation_lt_one i).le).trans (WarmPatchElimination.factor_bounds neg a i).1
  rw [← Finset.prod_erase_mul _ (factor (flip neg e) a) (Finset.mem_univ e),
    ← Finset.prod_erase_mul _ (factor neg a) (Finset.mem_univ e),same]
  change common*factor (flip neg e) a e ≤ (193/192:ℚ)*(common*factor neg a e)
  calc
    _ ≤ common*((193/192:ℚ)*factor neg a e) := mul_le_mul_of_nonneg_left (factor_flip neg e a) c0
    _ = _ := by ring

theorem mass_flip_le (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ) (nonneg : ∀ a,0≤w a) :
    mass (flip neg e) w ≤ (193/192:ℚ)*mass neg w := by
  simp only [mass,WarmPatchObservations.weight,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hh := mul_le_mul_of_nonneg_left (product_flip neg e a)
    (mul_nonneg (nonneg a) (WarmPatchElimination.baseWeight_pos a).le)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

theorem bands (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) :
    if neg e then read neg e w ≤ 7/16 else 9/16 ≤ read neg e w := by
  have Z := WarmPatchObservations.mass_pos neg w nonneg support
  have identity := mass_identity neg e w
  have ratio := mass_flip_le neg e w nonneg
  cases h : neg e
  · norm_num [coefficient,switchedCoefficient,h,z] at identity
    change (9/16:ℚ)≤ contactMass neg e w/mass neg w
    apply (le_div_iff₀ Z).mpr
    linarith only [identity,ratio]
  · norm_num [coefficient,switchedCoefficient,h,z] at identity
    change contactMass neg e w/mass neg w≤(7/16:ℚ)
    apply (div_le_iff₀ Z).mpr
    linarith only [identity,ratio]

end PhysicalPnp.WarmPatchContact
