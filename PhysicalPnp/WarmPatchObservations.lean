import PhysicalPnp.WarmPatchElimination

/-! Public posterior observations of the retained patch field. A single
nonnegative weight may depend on all its spins, including any jointly feasible
hard pin event. -/

namespace PhysicalPnp.WarmPatchObservations

open IsingPatchNetwork (Cable Patches)
open IsingPatchLayout (State fieldEquiv)
open WarmPatchElimination (attenuation factor baseWeight z)

set_option synthInstance.maxSize 2048

def weight (neg : Cable N → Bool) (a : Patches N) : ℚ := baseWeight a * ∏ e,factor neg a e

def mass (neg : Cable N → Bool) (w : Patches N → ℚ) : ℚ := ∑ a,w a*weight neg a

def blind (w : Patches N → ℚ) : ℚ := ∑ a,w a*baseWeight a

def mean (neg : Cable N → Bool) (w f : Patches N → ℚ) : ℚ :=
  mass neg (fun a => w a * f a) / mass neg w

def blindMean (w f : Patches N → ℚ) : ℚ := blind (fun a => w a*f a) / blind w

theorem microscopic_mass (neg : Cable N → Bool) (w : Patches N → ℚ) :
    mass neg w = ∑ x : State N,w ((fieldEquiv N).symm x).1 * z^IsingSignedPatch.physicalEnergy neg x :=
  (WarmPatchElimination.observable neg w).symm

theorem microscopic_mean (neg : Cable N → Bool) (w f : Patches N → ℚ) :
    mean neg w f =
      (∑ x : State N,(w ((fieldEquiv N).symm x).1 * f ((fieldEquiv N).symm x).1) *
        z^IsingSignedPatch.physicalEnergy neg x) /
        (∑ x : State N,w ((fieldEquiv N).symm x).1 * z^IsingSignedPatch.physicalEnergy neg x) := by
  rw [mean,microscopic_mass,microscopic_mass]

theorem weight_pos (neg : Cable N → Bool) (a : Patches N) : 0 < weight neg a :=
  mul_pos (WarmPatchElimination.baseWeight_pos a) (Finset.prod_pos (fun e _ =>
    (sub_pos.mpr (WarmPatchElimination.attenuation_lt_one e)).trans_le (WarmPatchElimination.factor_bounds neg a e).1))

private theorem support_sum {A : Type*} [Fintype A] (v w : A→ℚ) (pos : ∀ a, 0<v a)
    (nonneg : ∀ a,0≤w a) (support : ∃ a,0<w a) : 0 < ∑ a,w a*v a := by
  obtain ⟨a,h⟩ := support
  exact (mul_pos h (pos a)).trans_le (Finset.single_le_sum (fun i _ => mul_nonneg (nonneg i) (pos i).le)
    (Finset.mem_univ a))

theorem mass_pos (neg : Cable N → Bool) (w : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃ a,0<w a) : 0 < mass neg w :=
  support_sum _ _ (weight_pos neg) nonneg support

theorem blind_pos (w : Patches N → ℚ) (nonneg : ∀ a,0≤w a) (support : ∃ a,0<w a) : 0 < blind w :=
  support_sum _ _ WarmPatchElimination.baseWeight_pos nonneg support

private theorem ratio_mem {A : Type*} [Fintype A] (v w f : A→ℚ) (pos : ∀ a,0<v a)
    (nonneg : ∀ a,0≤w a) (support : ∃ a,0<w a) (bounded : ∀ a,0≤f a ∧ f a≤1) :
    0 ≤ (∑ a,(w a*f a)*v a)/(∑ a,w a*v a) ∧ (∑ a,(w a*f a)*v a)/(∑ a,w a*v a) ≤ 1 := by
  have den := support_sum v w pos nonneg support
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (nonneg a) (bounded a).1)
      (pos a).le)) den.le
  · apply (div_le_one den).mpr
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (nonneg a) (bounded a).2) (pos a).le

theorem mean_mem (neg : Cable N → Bool) (w f : Patches N → ℚ) (nonneg : ∀ a,0≤w a)
    (support : ∃ a,0<w a) (bounded : ∀ a,0≤f a ∧ f a≤1) : 0 ≤ mean neg w f ∧ mean neg w f ≤ 1 :=
  ratio_mem _ _ _ (weight_pos neg) nonneg support bounded

theorem blind_mem (w f : Patches N → ℚ) (nonneg : ∀ a,0≤w a)
    (support : ∃ a,0<w a) (bounded : ∀ a,0≤f a ∧ f a≤1) : 0 ≤ blindMean w f ∧ blindMean w f ≤ 1 :=
  ratio_mem _ _ _ WarmPatchElimination.baseWeight_pos nonneg support bounded

def Band (neg : Cable N → Bool) (R : ℚ) := ∀ a : Patches N,
  1 ≤ R*(∏ e,factor neg a e) ∧ (∏ e,factor neg a e) ≤ R

theorem masses (neg : Cable N → Bool) (R : ℚ) (band : Band neg R) (w : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) : blind w ≤ R*mass neg w ∧ mass neg w ≤ R*blind w := by
  simp only [mass,blind,Finset.mul_sum,weight]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    have hi := mul_le_mul_of_nonneg_left (band a).1 (mul_nonneg (nonneg a) (WarmPatchElimination.baseWeight_pos a).le)
    simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hi
  · apply Finset.sum_le_sum
    intro a _
    have hi := mul_le_mul_of_nonneg_left (band a).2 (mul_nonneg (nonneg a) (WarmPatchElimination.baseWeight_pos a).le)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hi

private theorem ratios {R a b c d : ℚ} (r : 0≤R) (c0 : 0≤c) (b0 : 0<b) (d0 : 0<d)
    (ac : a≤R*c) (db : d≤R*b) : a/b ≤ R^2*(c/d) := by
  rw [← mul_div_assoc,div_le_div_iff₀ b0 d0]
  calc
    a*d ≤ (R*c)*(R*b) := mul_le_mul ac db d0.le (mul_nonneg r c0)
    _ = R^2*c*b := by ring

/-- Each posterior mean lies within the multiplicative factor R² of the
same sign-blind reweighted measure, even for a rare hard-conditioning event. -/
theorem mean_distortion (neg : Cable N → Bool) (R : ℚ) (r : 0≤R) (band : Band neg R)
    (w f : Patches N → ℚ) (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) (f0 : ∀ a,0≤f a) :
    mean neg w f ≤ R^2*blindMean w f ∧ blindMean w f ≤ R^2*mean neg w f := by
  let p a := w a*f a
  have h0 a : 0≤p a := mul_nonneg (nonneg a) (f0 a)
  have b := blind_pos w nonneg support
  have d := mass_pos neg w nonneg support
  have ap : 0≤blind p := Finset.sum_nonneg fun a _ => mul_nonneg (h0 a) (WarmPatchElimination.baseWeight_pos a).le
  have cp : 0≤mass neg p := Finset.sum_nonneg fun a _ => mul_nonneg (h0 a) (weight_pos neg a).le
  have num := masses neg R band p h0
  have den := masses neg R band w nonneg
  exact ⟨ratios r ap d b num.2 den.1,ratios r cp b d num.1 den.2⟩

theorem single_error (neg : Cable N → Bool) {R : ℚ} (r : 1≤R) (band : Band neg R)
    (w f : Patches N → ℚ) (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) (bounded : ∀ a,0≤f a ∧ f a≤1) :
    |mean neg w f - blindMean w f| ≤ R^2-1 := by
  obtain ⟨left,right⟩ := mean_distortion neg R (by linarith) band w f nonneg support (fun a => (bounded a).1)
  have sq : 0≤R^2-1 := by nlinarith
  have m := mean_mem neg w f nonneg support bounded
  have b := blind_mem w f nonneg support bounded
  apply abs_sub_le_iff.mpr
  constructor
  · nlinarith only [left,mul_nonneg sq (sub_nonneg.mpr b.2)]
  · nlinarith only [right,mul_nonneg sq (sub_nonneg.mpr m.2)]

private theorem shift (neg : Cable N → Bool) (w f g : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) (b : ℚ) (h : ∀ a,f a≤g a+b) :
    mean neg w f ≤ mean neg w g + b := by
  have den := mass_pos neg w nonneg support
  unfold mean
  apply (div_le_iff₀ den).mpr
  rw [add_mul,div_mul_cancel₀ _ den.ne',mass,mass,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  calc
    (w a*f a)*weight neg a ≤ (w a*(g a+b))*weight neg a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h a) (nonneg a)) (weight_pos neg a).le
    _ = _ := by ring

theorem mean_lipschitz (neg : Cable N → Bool) (w f g : Patches N → ℚ)
    (nonneg : ∀ a,0≤w a) (support : ∃a,0<w a) (b : ℚ) (h : ∀ a,|f a-g a|≤b) :
    |mean neg w f - mean neg w g| ≤ b := by
  apply abs_sub_le_iff.mpr
  constructor
  · have cmp := shift neg w f g nonneg support b (fun a => by linarith only [(abs_sub_le_iff.mp (h a)).1])
    linarith only [cmp]
  · have cmp := shift neg w g f nonneg support b (fun a => by linarith only [(abs_sub_le_iff.mp (h a)).2])
    linarith only [cmp]

end PhysicalPnp.WarmPatchObservations
