import PhysicalPnp.WarmPatchContact

/-! Locate the microscopic contact and evaluate it at any fixed patch field.
The two possible values of the last hidden spin receive the exact prefix
transfer weights, followed by the final signed unit interaction. -/

namespace PhysicalPnp.WarmPatchContact

open IsingPatchNetwork (Cable Patches terminal)
open IsingPatchLayout (len steps ends)
open WarmPatchElimination (z factor attenuation)
open WarmPatchObservations (mass weight)

set_option synthInstance.maxSize 2048

private theorem interior_pos (e : Cable N) : 0 < len e := by
  have order : e.1.val.1.val < e.1.val.2.val := e.1.property
  have bound := e.1.val.2.isLt
  have length := WarmCableScale.cable_length e
  have eq := IsingPatchLayout.steps_eq e
  omega

def lastHidden (e : Cable N) : Fin (len e) := ⟨len e-1,by have := interior_pos e; omega⟩

theorem addresses (e : Cable N) :
    ends (bond e) =
      (.inr ⟨e,lastHidden e⟩,.inl (IsingPatchLayout.endpoint e true)) := by
  have pos := interior_pos e
  have eq := IsingPatchLayout.steps_eq e
  simp [ends,bond,IsingPatchLayout.station,lastHidden,show len e≠0 by omega,
    show len e≠steps e by omega,eq,show steps e≠0 by omega]

theorem adjacent (e : Cable N) :
    let l := IsingPatchLayout.position (ends (bond e)).1
    let r := IsingPatchLayout.position (ends (bond e)).2
    Nat.dist l.1 r.1 + Nat.dist l.2 r.2 = 1 := IsingPatchLayout.unit_distance _

def fixed (a b : Patches N) : ℚ := if b=a then 1 else 0

@[simp] theorem mass_fixed (neg : Cable N → Bool) (a : Patches N) :
    mass neg (fixed a) = weight neg a := by
  classical
  simp [mass,fixed,ite_mul]

theorem transfer (neg : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) :
    (1-z^2)*read neg e w =
      coefficient (neg e) + switchedCoefficient (neg e)*(mass (flip neg e) w/mass neg w) := by
  have h := WarmPatchObservations.mass_pos neg w nonneg support
  rw [read,← mul_div_assoc,mass_identity,add_div,mul_div_cancel_right₀ _ h.ne',mul_div_assoc]

private theorem fixed_cross (neg : Cable N → Bool) (e : Cable N) (a : Patches N) :
    weight (flip neg e) a * factor neg a e = weight neg a * factor (flip neg e) a e := by
  have same : (∏ i ∈ Finset.univ.erase e,factor (flip neg e) a i) = ∏ i ∈ Finset.univ.erase e,factor neg a i := by
    apply Finset.prod_congr rfl
    intro i h
    simp only [factor,WarmPatchElimination.right,flip,Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [weight,weight,← Finset.prod_erase_mul _ (factor (flip neg e) a) (Finset.mem_univ e),
    ← Finset.prod_erase_mul _ (factor neg a) (Finset.mem_univ e),same]
  ring

theorem fixed_read (neg : Cable N → Bool) (e : Cable N) (a : Patches N) :
    read neg e (fixed a) =
      (coefficient (neg e) + switchedCoefficient (neg e)*(factor (flip neg e) a e / factor neg a e))/(1-z^2) := by
  have nonneg b : 0 ≤ fixed a b := by unfold fixed; split <;> norm_num
  have sup : ∃ b,0<fixed a b := ⟨a,by simp [fixed]⟩
  have result := transfer neg e (fixed a) nonneg sup
  rw [mass_fixed,mass_fixed] at result
  have pos1 := WarmPatchObservations.weight_pos neg a
  have pos2 := (sub_pos.mpr (WarmPatchElimination.attenuation_lt_one e)).trans_le
    (WarmPatchElimination.factor_bounds neg a e).1
  have ratio : weight (flip neg e) a / weight neg a = factor (flip neg e) a e / factor neg a e :=
    (div_eq_div_iff pos1.ne' pos2.ne').mpr ((fixed_cross neg e a).trans (mul_comm _ _))
  rw [ratio] at result
  apply (eq_div_iff (by norm_num [z])).mpr
  simpa only [mul_comm (1-z^2)] using result

/-- Relative excess of the prefix weight when its last hidden spin agrees
with the unmodified right patch terminal. The prefix has len(e) bonds. -/
def skew (a : Patches N) (e : Cable N) : ℚ :=
  if terminal a e false = terminal a e true then (1/7:ℚ)^(len e) else -(1/7:ℚ)^(len e)

theorem skew_range (a : Patches N) (e : Cable N) : -1 < skew a e ∧ skew a e < 1 := by
  have lo : 0 < (1/7:ℚ)^(len e) := by positivity
  have hi : (1/7:ℚ)^(len e) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (interior_pos e).ne'
  unfold skew
  split <;> constructor <;> linarith

private theorem factor_skew (neg : Cable N → Bool) (a : Patches N) (e : Cable N) :
    factor neg a e = if neg e then 1-skew a e/7 else 1+skew a e/7 := by
  have decay : attenuation e = (1/7:ℚ)^(len e)/7 := by
    rw [attenuation,← IsingPatchLayout.steps_eq,pow_succ]
    ring
  cases s : neg e <;> cases l : terminal a e false <;> cases r : terminal a e true <;>
    simp [factor,WarmPatchElimination.right,s,l,r,skew,decay] <;> ring

private theorem fractions (k : ℚ) (lo : -1<k) (hi : k<1) :
    (1-z*((1-k/7)/(1+k/7)))/(1-z^2) = (1+k)/(1+k+z*(1-k)) ∧
    (-(z^2)+z*((1+k/7)/(1-k/7)))/(1-z^2) = z*(1+k)/(z*(1+k)+(1-k)) := by
  have a : 7+k ≠ 0 := by linarith
  have b : 7-k ≠ 0 := by linarith
  have a' : 1+k/7 ≠ 0 := by linarith
  have b' : 1-k/7 ≠ 0 := by linarith
  have c : 1+k+(3/4:ℚ)*(1-k) ≠ 0 := by linarith
  have d : (3/4:ℚ)*(1+k)+(1-k) ≠ 0 := by linarith
  unfold z
  constructor <;> field_simp [a,b,a',b',c,d] <;> ring_nf <;> field_simp [a,b] <;> ring

/-- Exact microscopic probability at any prescribed patch assignment, for
both values of the target sign and all sign choices on the other cables. -/
theorem prefix_read (neg : Cable N → Bool) (e : Cable N) (a : Patches N) :
    let A := 1+skew a e
    let B := 1-skew a e
    read neg e (fixed a) = if neg e then z*A/(z*A+B) else A/(A+z*B) := by
  dsimp only
  rw [fixed_read,factor_skew,factor_skew]
  have range := skew_range a e
  cases h : neg e
  · simpa [coefficient,switchedCoefficient,flip,h,sub_eq_add_neg] using (fractions _ range.1 range.2).1
  · simpa [coefficient,switchedCoefficient,flip,h,sub_eq_add_neg] using (fractions _ range.1 range.2).2

end PhysicalPnp.WarmPatchContact
