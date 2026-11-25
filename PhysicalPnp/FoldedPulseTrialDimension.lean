import PhysicalPnp.FoldedPulseKinetic
import PhysicalPnp.FoldedPulseMixtureProbe
import PhysicalPnp.QuantumSearchRegister

/-! A single finite library for the matched singleton files. Coefficients
may be chosen after the mark is known. Each mark has a coupling budget
independent of those coefficients, and the sum of budgets is at most the
number of individually normalized modes. -/
namespace PhysicalPnp.FoldedSAT.Pulse.TrialDimension

open MeasureTheory Set
open ProbeFiles (Signs word)
open QuantumSearchRegister (Memory combination)

noncomputable section

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H]

abbrev Coefficients (I : Type*) [Fintype I] := {a : Memory I // ‖a‖=1}

abbrev unitVolume : Measure ℝ := volume.restrict (Ioc 0 1)

def Normalized (φ : I → ℝ → H) : Prop :=
  ∀ i, (∫ x in (0:ℝ)..1, ‖φ i x‖^2)=1

def envelope (φ : I → ℝ → H) (x : ℝ) := ∑ i,‖φ i x‖^2

def marked (s : Signs (n+1)) (x : ℝ) :=
  value (RobustWitness.load (word s true)).source x

def budget (φ : I → ℝ → H) (s : Signs (n+1)) :=
  ∫ x,marked s x * envelope φ x ∂unitVolume

def rawCoupling (s : Signs (n+1)) (ψ : ℝ → H) :=
  coupling (RobustWitness.load (word s true)).source ψ

theorem envelope_nonneg (φ : I → ℝ → H) (x : ℝ) : 0 ≤ envelope φ x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg ‖φ i x‖)

omit [Fintype I] in
private theorem mode_mass (φ : I → ℝ → H) (normed : Normalized φ) (i : I) :
    (∫ x,‖φ i x‖^2 ∂unitVolume)=1 := by
  rw [←intervalIntegral.integral_of_le zero_le_one]
  exact normed i

omit [Fintype I] in
private theorem mode_int (φ : I → ℝ → H) (normed : Normalized φ) (i : I) :
    Integrable (fun x => ‖φ i x‖^2) unitVolume :=
  Integrable.of_integral_ne_zero ((mode_mass φ normed i).trans_ne one_ne_zero)

private theorem envelope_int (φ : I → ℝ → H) (normed : Normalized φ) :
    Integrable (envelope φ) unitVolume := integrable_finset_sum _ (fun i _ => mode_int φ normed i)

private theorem budget_int (φ : I → ℝ → H) (normed : Normalized φ) (s : Signs (n+1)) :
    Integrable (fun x => marked s x*envelope φ x) unitVolume :=
  (envelope_int φ normed).bdd_mul (continuous_value _).aestronglyMeasurable
    ⟨1,fun x => by unfold marked; rw [Real.norm_of_nonneg (bounds _ x).1]; exact (bounds _ x).2⟩

theorem envelope_mass (φ : I → ℝ → H) (normed : Normalized φ) :
    (∫ x,envelope φ x ∂unitVolume) = Fintype.card I := by
  change (∫ x,∑ i,‖φ i x‖^2 ∂unitVolume) = _
  rw [integral_finset_sum _ (fun i _ => mode_int φ normed i)]
  simp [mode_mass φ normed]

theorem sum_budget (n : ℕ) (φ : I → ℝ → H) (normed : Normalized φ) :
    (∑ s : Signs (n+1),budget φ s) ≤ Fintype.card I := by
  have h (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∑ s : Signs (n+1),marked s t*envelope φ t) ≤ envelope φ t := by
    rw [←Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (MixtureProbe.sum_field n ⟨t,ht.1.le,ht.2⟩) (envelope_nonneg φ t)
  calc
    _ = ∫ x, ∑ s : Signs (n+1),marked s x*envelope φ x ∂unitVolume :=
      (integral_finset_sum _ (fun s _ => budget_int φ normed s)).symm
    _ ≤ ∫ x,envelope φ x ∂unitVolume := integral_mono_ae
      (integrable_finset_sum _ (fun s _ => budget_int φ normed s)) (envelope_int φ normed)
      (by filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx using h x hx)
    _ = _ := envelope_mass φ normed

variable [NormedSpace ℂ H]

def state (φ : I → ℝ → H) (a : Coefficients I) (x : ℝ) := ∑ i,a.val i • φ i x

theorem pointwise (φ : I → ℝ → H) (a : Coefficients I) (x : ℝ) :
    ‖state φ a x‖^2 ≤ envelope φ x := combination a.val a.property (fun i => φ i x)

theorem coupling_le_budget (φ : I → ℝ → H) (normed : Normalized φ) (s : Signs (n+1))
    (a : Coefficients I) : rawCoupling s (state φ a) ≤ budget φ s := by
  rw [rawCoupling,coupling,intervalIntegral.integral_of_le zero_le_one]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall
    (fun x => mul_nonneg (bounds _ x).1 (sq_nonneg _))) (budget_int φ normed s)
    (Filter.Eventually.of_forall (fun x => mul_le_mul_of_nonneg_left (pointwise φ a x) (bounds _ x).1))

/-- The choice of unit coefficients is a separate arbitrary function of
the whole marked input. -/
theorem sum_coupling (n : ℕ) (φ : I → ℝ → H) (normed : Normalized φ) (choose : Signs (n+1) → Coefficients I) :
    (∑ s : Signs (n+1),rawCoupling s (state φ (choose s))) ≤ Fintype.card I :=
  (Finset.sum_le_sum (fun s _ => coupling_le_budget φ normed s (choose s))).trans (sum_budget n φ normed)

omit [NormedSpace ℂ H] in
private theorem count_from_budget (n : ℕ) (φ : I → ℝ → H) (normed : Normalized φ) (θ : ℝ)
    (all : ∀ s : Signs (n+1),θ ≤ budget φ s) : θ*(2:ℝ)^(n+1) ≤ Fintype.card I := by
  have lower := (Finset.sum_le_sum (s := (Finset.univ : Finset (Signs (n+1)))) (fun s _ => all s)).trans
    (sum_budget n φ normed)
  simpa only [Finset.sum_const,Finset.card_univ,Signs,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm θ] using lower

theorem dimension_lower (n : ℕ) (φ : I → ℝ → H) (normed : Normalized φ) (θ : ℝ)
    (successful : ∀ s : Signs (n+1),∃ a : Coefficients I, θ ≤ rawCoupling s (state φ a)) :
    θ*(2:ℝ)^(n+1) ≤ Fintype.card I := by
  apply count_from_budget n φ normed θ
  intro s
  obtain ⟨a,h⟩ := successful s
  exact h.trans (coupling_le_budget φ normed s a)

/-- The actual kinetic-minus-potential trial energy, on scalar complex
wavefunctions viewed along the real spatial axis. -/
def trialEnergy (κ : ℝ) (φ : I → ℝ → ℂ) (s : Signs (n+1)) (a : Coefficients I) :=
  κ*UnitIntervalKinetic.energy (deriv (state φ a))-rawCoupling s (state φ a)

/-- The admissible set may vary with the file. Its infimum need not be
attained. For the kinetic interpretation it can be restricted to smooth
unit states, or to any other chosen differentiable trial class. -/
theorem infimum_dimension (n : ℕ) (φ : I → ℝ → ℂ) (normed : Normalized φ) (κ θ : ℝ)
    (nonnegative : 0≤κ) (allowed : Signs (n+1) → Set (Coefficients I))
    (nonempty : ∀ s,(allowed s).Nonempty)
    (negative : ∀ s,sInf ((trialEnergy κ φ s) '' allowed s) ≤ -θ) :
    θ*(2:ℝ)^(n+1) ≤ Fintype.card I := by
  apply count_from_budget n φ normed θ
  intro s
  have floor : -budget φ s ≤ sInf ((trialEnergy κ φ s) '' allowed s) := by
    apply le_csInf ((nonempty s).image _)
    rintro _ ⟨a,_,rfl⟩
    have potential := coupling_le_budget φ normed s a
    have kinetic := mul_nonneg nonnegative (UnitIntervalKinetic.energy_nonneg (deriv (state φ a)))
    unfold trialEnergy
    linarith
  linarith [negative s]

theorem infimum_quarter (n : ℕ) (φ : I → ℝ → ℂ) (normed : Normalized φ) (κ : ℝ)
    (nonnegative : 0≤κ) (allowed : Signs (n+1) → Set (Coefficients I))
    (nonempty : ∀ s,(allowed s).Nonempty)
    (negative : ∀ s,sInf ((trialEnergy κ φ s) '' allowed s) ≤ -(1/4)) :
    2^(n+1) ≤ 4*Fintype.card I := by
  have required := infimum_dimension n φ normed κ (1/4) nonnegative allowed nonempty negative
  exact_mod_cast (by linarith : (2:ℝ)^(n+1) ≤ 4*(Fintype.card I:ℝ))

end
end PhysicalPnp.FoldedSAT.Pulse.TrialDimension
