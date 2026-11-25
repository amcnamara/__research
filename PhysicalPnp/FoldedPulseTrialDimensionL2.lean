import PhysicalPnp.FoldedPulseTrialDimension
import Mathlib.MeasureTheory.Function.L2Space

/-! An orthonormal library in the actual complex L² space of the unit
interval. Its coefficient norm and the integrated squared norm of the
pointwise synthesis agree. -/
namespace PhysicalPnp.FoldedSAT.Pulse.TrialDimension

open MeasureTheory
open scoped InnerProductSpace
open ProbeFiles (Signs)

noncomputable section

abbrev SpatialL2 := Lp ℂ 2 unitVolume

variable {I : Type*} [Fintype I]

def modes (φ : I → SpatialL2) (i : I) (x : ℝ) : ℂ := φ i x

theorem l2_mass (f : SpatialL2) : (∫ x in (0:ℝ)..1, ‖f x‖^2) = ‖f‖^2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h := L2.inner_def (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at h
  exact h.symm

omit [Fintype I] in
theorem orthonormal_modes (φ : I → SpatialL2) (orthogonal : Orthonormal ℂ φ) : Normalized (modes φ) := by
  intro i
  change (∫ x in (0:ℝ)..1, ‖φ i x‖^2) = 1
  rw [l2_mass,orthogonal.norm_eq_one]
  norm_num

def synthesis (φ : I → SpatialL2) (a : Coefficients I) : SpatialL2 := ∑ i,a.val i • φ i

/-- L² functions are classes modulo equality almost everywhere. Synthesis
in that space agrees with the pointwise state to precisely this extent. -/
theorem synthesis_ae (φ : I → SpatialL2) (a : Coefficients I) :
    (fun x => synthesis φ a x) =ᵐ[unitVolume] state (modes φ) a := by
  classical
  have s (part : Finset I) :
      (fun x => (∑ i ∈ part,a.val i • φ i : SpatialL2) x) =ᵐ[unitVolume]
      (fun x => ∑ i ∈ part,a.val i • (φ i x)) := by
    induction part using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 unitVolume)
    | insert i rest fresh ih =>
      simp only [Finset.sum_insert fresh]
      filter_upwards [Lp.coeFn_add (a.val i • φ i) (∑ j ∈ rest,a.val j • φ j),
        Lp.coeFn_smul (a.val i) (φ i),ih] with x add smul prev
      simpa only [Pi.add_apply,Pi.smul_apply,smul,prev] using add
  exact s Finset.univ

theorem synthesis_unit (φ : I → SpatialL2) (orthogonal : Orthonormal ℂ φ) (a : Coefficients I) :
    ‖synthesis φ a‖^2=1 := by
  calc
    _ = Complex.re ⟪synthesis φ a,synthesis φ a⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = Complex.re (∑ i,(starRingEnd ℂ) (a.val i)*a.val i) :=
      congrArg Complex.re (orthogonal.inner_sum _ _ Finset.univ)
    _ = ∑ i,‖a.val i‖^2 := by simp [Complex.re_sum,RCLike.conj_mul,←Complex.ofReal_pow]
    _ = _ := by rw [←PiLp.norm_sq_eq_of_L2,a.property]; norm_num

theorem orthonormal_state (φ : I → SpatialL2) (orthogonal : Orthonormal ℂ φ) (a : Coefficients I) :
    (∫ x in (0:ℝ)..1, ‖state (modes φ) a x‖^2)=1 := by
  calc
    _ = ∫ x in (0:ℝ)..1, ‖synthesis φ a x‖^2 := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae ((synthesis_ae φ a).mono (fun x h => congrArg (fun z : ℂ => ‖z‖^2) h.symm))
    _ = _ := (l2_mass _).trans (synthesis_unit φ orthogonal a)

theorem orthonormal_dimension (n : ℕ) (φ : I → SpatialL2) (orthogonal : Orthonormal ℂ φ)
    (θ : ℝ) (tuned : ∀ s : Signs (n+1),∃ a : Coefficients I, θ ≤ rawCoupling s (state (modes φ) a)) :
    θ*(2:ℝ)^(n+1) ≤ Fintype.card I :=
  dimension_lower n (modes φ) (orthonormal_modes φ orthogonal) θ tuned

theorem coupling_congr_ae (s : Signs (n+1)) {f g : ℝ → ℂ} (same : f =ᵐ[unitVolume] g) :
    rawCoupling s f = rawCoupling s g := by
  simp only [rawCoupling,coupling,intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (same.mono (fun x h => congrArg (fun z : ℂ => marked s x * ‖z‖^2) h))

/-- Intrinsic dimension of any common complex trial subspace. Both the
unit vector and its coefficients can depend on the complete input. -/
theorem subspace_dimension (n : ℕ) (P : Submodule ℂ SpatialL2) [FiniteDimensional ℂ P]
    (θ : ℝ) (tuned : ∀ s : Signs (n+1),∃ u : P, ‖u‖=1 ∧ θ ≤ rawCoupling s (u.val : ℝ → ℂ)) :
    θ*(2:ℝ)^(n+1) ≤ Module.finrank ℂ P := by
  classical
  let B := stdOrthonormalBasis ℂ P
  let φ := P.subtypeₗᵢ ∘ B
  have orth : Orthonormal ℂ φ := B.orthonormal
  have promised (s : Signs (n+1)) : ∃ a : Coefficients _, θ ≤ rawCoupling s (state (modes φ) a) := by
    obtain ⟨u,unit,hit⟩ := tuned s
    let a : Coefficients _ := ⟨B.repr u,(B.repr.norm_map u).trans unit⟩
    have same : synthesis φ a = u.val := calc
      _ = P.subtypeₗᵢ (∑ i,B.repr u i • B i) := by simp [synthesis,φ,a]
      _ = _ := congrArg P.subtypeₗᵢ (B.sum_repr u)
    have ae := synthesis_ae φ a
    rw [same] at ae
    exact ⟨a,hit.trans_eq (coupling_congr_ae s ae)⟩
  simpa only [Fintype.card_fin] using orthonormal_dimension n φ orth θ promised

end
end PhysicalPnp.FoldedSAT.Pulse.TrialDimension
