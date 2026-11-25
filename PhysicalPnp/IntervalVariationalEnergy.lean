import PhysicalPnp.UnitIntervalKinetic

/-! The infimum of the kinetic-minus-potential quadratic form for
normalized real C¹ trial states on the unit interval, with free endpoints.
All energy statements are properties of this specified variational model. -/
namespace PhysicalPnp.IntervalVariationalEnergy

open MeasureTheory Set
open UnitIntervalKinetic (energy)

noncomputable section

structure State where
  amplitude : ℝ → ℝ
  smooth : ContDiff ℝ 1 amplitude
  normalized : (∫ x in (0:ℝ)..1, ‖amplitude x‖^2) = 1

def uniform : State := ⟨fun _ => 1,contDiff_const,by simp⟩
instance : Nonempty State := ⟨uniform⟩

def interaction (V : ℝ → ℝ) (s : State) : ℝ := ∫ x in (0:ℝ)..1, V x * ‖s.amplitude x‖^2
def trial (κ : ℝ) (V : ℝ → ℝ) (s : State) : ℝ := κ*energy (deriv s.amplitude) - interaction V s
def ground (κ : ℝ) (V : ℝ → ℝ) : ℝ := sInf (Set.range (trial κ V))

theorem trial_uniform (κ : ℝ) (V : ℝ → ℝ) :
    trial κ V uniform = -(∫ x in (0:ℝ)..1, V x) := by
  simp [trial,uniform,interaction,energy,deriv_const']

theorem interaction_mono_add (s : State) {V W : ℝ → ℝ} (v : ContinuousOn V (Icc 0 1))
    (w : ContinuousOn W (Icc 0 1)) {δ : ℝ} (bound : ∀ x ∈ Icc 0 1, W x ≤ V x+δ) :
    interaction W s ≤ interaction V s+δ := by
  let dens (x : ℝ) := ‖s.amplitude x‖^2
  have cd : Continuous dens := s.smooth.continuous.norm.pow 2
  have hw := (w.mul cd.continuousOn).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have hv := (v.mul cd.continuousOn).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have hd := cd.intervalIntegrable (μ:=volume) 0 1
  calc
    _ ≤ ∫ x in (0:ℝ)..1, V x*dens x + δ*dens x := by
      apply intervalIntegral.integral_mono_on zero_le_one hw (hv.add (hd.const_mul _))
      intro x hx
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (bound x hx) (sq_nonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_add hv (hd.const_mul _),intervalIntegral.integral_const_mul,
        show (∫ x in (0:ℝ)..1, dens x) = 1 from s.normalized,mul_one]
      rfl

private theorem bounded {κ : ℝ} (kinetic : 0 ≤ κ) {V : ℝ → ℝ} (v : ContinuousOn V (Icc 0 1)) :
    BddBelow (Set.range (trial κ V)) := by
  obtain ⟨x,_,maximum⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) v
  refine ⟨-V x,?_⟩
  rintro y ⟨s,rfl⟩
  have h := interaction_mono_add s (V:=fun _ => 0) continuousOn_const v
    (δ:=V x) (fun t ht => by simpa using maximum ht)
  have zero : interaction (fun _ => 0) s = 0 := by simp [interaction]
  rw [zero,zero_add] at h
  unfold trial
  linarith [mul_nonneg kinetic (UnitIntervalKinetic.energy_nonneg (deriv s.amplitude))]

theorem le_ground {b κ : ℝ} {V : ℝ → ℝ} (all : ∀ s, b ≤ trial κ V s) : b ≤ ground κ V :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨s,rfl⟩; exact all s)

theorem ground_le {κ : ℝ} (kinetic : 0 ≤ κ) {V : ℝ → ℝ} (v : ContinuousOn V (Icc 0 1))
    (s : State) : ground κ V ≤ trial κ V s := csInf_le (bounded kinetic v) ⟨s,rfl⟩

theorem uniform_bound {κ : ℝ} (kinetic : 0 ≤ κ) {V : ℝ → ℝ} (v : ContinuousOn V (Icc 0 1)) :
    ground κ V ≤ -(∫ x in (0:ℝ)..1, V x) := (ground_le kinetic v uniform).trans_eq (trial_uniform _ _)

/-- With a fixed positive kinetic coefficient, localization can lower
the uniform trial energy by at most the square of the potential area
divided by that coefficient. -/
theorem area_bounds {κ : ℝ} (kinetic : 0 < κ) {V : ℝ → ℝ} (v : ContinuousOn V (Icc 0 1))
    (positive : ∀ x ∈ Icc 0 1, 0 ≤ V x) :
    let a := (∫ x in (0:ℝ)..1, V x)
    (-a-a^2/κ ≤ ground κ V ∧ ground κ V ≤ -a) := by
  let a := ∫ x in (0:ℝ)..1, V x
  refine ⟨le_ground (fun s => ?_),uniform_bound kinetic.le v⟩
  let e := energy (deriv s.amplitude)
  have estimate := UnitIntervalKinetic.potential_C1 s.amplitude s.normalized s.smooth V v positive
  change interaction V s ≤ (1+2*Real.sqrt e)*a at estimate
  have sq : (Real.sqrt e)^2=e := Real.sq_sqrt (UnitIntervalKinetic.energy_nonneg _)
  have identity : κ*e-(1+2*Real.sqrt e)*a - (-a-a^2/κ) = (κ*Real.sqrt e-a)^2/κ := by
    field_simp
    linear_combination κ^2 * sq.symm
  have nonneg := div_nonneg (sq_nonneg (κ*Real.sqrt e-a)) kinetic.le
  change -a-a^2/κ ≤ κ*e-interaction V s
  linarith

theorem perturbation {κ δ : ℝ} (kinetic : 0 ≤ κ) {V W : ℝ → ℝ}
    (v : ContinuousOn V (Icc 0 1)) (w : ContinuousOn W (Icc 0 1))
    (close : ∀ x ∈ Icc 0 1, |V x-W x| ≤ δ) : |ground κ V-ground κ W| ≤ δ := by
  have side (A B : ℝ → ℝ) (ca : ContinuousOn A (Icc 0 1)) (cb : ContinuousOn B (Icc 0 1))
      (h : ∀ x ∈ Icc 0 1, B x ≤ A x+δ) : ground κ A-δ ≤ ground κ B := by
    apply le_ground
    intro s
    have coupled := interaction_mono_add s ca cb h
    have lower := ground_le kinetic ca s
    unfold trial at lower ⊢
    linarith
  have left := side V W v w (fun x hx => by linarith [(abs_le.mp (close x hx)).1])
  have right := side W V w v (fun x hx => by linarith [(abs_le.mp (close x hx)).2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end PhysicalPnp.IntervalVariationalEnergy
