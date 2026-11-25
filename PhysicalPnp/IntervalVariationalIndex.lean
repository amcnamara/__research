import PhysicalPnp.IntervalVariationalEnergy
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A finite-dimensional variational count. A tested family consists of
linear combinations of C¹ trial waves. Every nonzero coefficient vector
must put the quadratic form strictly below the specified level, after
scaling by the mass of its wave. -/
namespace PhysicalPnp.IntervalVariationalIndex

open UnitIntervalKinetic (energy)
open MeasureTheory Set

noncomputable section

def excess (V : ℝ → ℝ) (θ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (V x-θ)*‖f x‖^2

def Family (I : Type*) (V : ℝ → ℝ) (κ θ : ℝ) : Prop :=
  ∃ W : (I → ℝ) →ₗ[ℝ] (ℝ → ℝ), (∀ a, ContDiff ℝ 1 (W a)) ∧
    ∀ a, a ≠ 0 → κ*energy (deriv (W a)) < excess V θ (W a)

def dimension (d : ℕ) (V : ℝ → ℝ) (κ θ : ℝ) := Family (Fin d) V κ θ

private def sample {J : Type*} (point : J → ℝ) : (ℝ → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun f j := f (point j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating at m points bounds the dimension whenever waves vanishing
at these points pay enough kinetic energy. No maximizing family or
operator eigenfunction is assumed to exist. -/
theorem point_bound {I J : Type*} [Fintype I] [Fintype J] {V : ℝ → ℝ} {κ θ : ℝ}
    (point : J → ℝ) (control : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∀ j, f (point j) = 0) →
      excess V θ f ≤ κ*energy (deriv f)) (family : Family I V κ θ) :
    Fintype.card I ≤ Fintype.card J := by
  obtain ⟨W,smooth,negative⟩ := family
  let E := (sample point).comp W
  have injective : Function.Injective E := by
    intro a b eq
    by_contra different
    have vanished : E (a-b) = 0 := by rw [map_sub,eq,sub_self]
    have h := control _ (smooth (a-b)) (fun j => congrFun vanished j)
    exact (not_lt_of_ge h) (negative _ (sub_ne_zero.mpr different))
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective injective

private def includeCoefficients {I J : Type*} [Fintype I] [DecidableEq J] (e : I ↪ J) :
    (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a j := ∑ i, if e i = j then a i else 0
  map_add' a b := by
    funext j
    simp only [Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c a := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

theorem subfamily {I J : Type*} [Fintype I] (e : I ↪ J) {V : ℝ → ℝ} {κ θ : ℝ}
    (family : Family J V κ θ) : Family I V κ θ := by
  classical
  obtain ⟨W,smooth,negative⟩ := family
  let L := includeCoefficients e
  have recover (a : I → ℝ) (i : I) : L a (e i) = a i := by simp [L,includeCoefficients,e.injective.eq_iff]
  refine ⟨W.comp L,fun a => smooth _,fun a ne => negative _ ?_⟩
  intro zero
  apply ne
  funext i
  rw [←recover a i,zero]
  rfl

theorem attain_smaller {J : Type*} [Fintype J] {V : ℝ → ℝ} {κ θ : ℝ} {d : ℕ}
    (family : Family J V κ θ) (fits : d ≤ Fintype.card J) : dimension d V κ θ :=
  subfamily ((Fin.castLEEmb fits).trans (Fintype.equivFin J).symm.toEmbedding) family

theorem monotone {V W : ℝ → ℝ} (cv : ContinuousOn V (Icc 0 1)) (cw : ContinuousOn W (Icc 0 1))
    {θ η : ℝ} (compare : ∀ x ∈ Icc 0 1, V x-θ ≤ W x-η) {f : ℝ → ℝ} (cf : Continuous f) :
    excess V θ f ≤ excess W η f := by
  have mass : ContinuousOn (fun x => ‖f x‖^2) (Icc 0 1) := (cf.norm.pow 2).continuousOn
  apply intervalIntegral.integral_mono_on zero_le_one
    (((cv.sub continuousOn_const).mul mass).intervalIntegrable_of_Icc zero_le_one)
    (((cw.sub continuousOn_const).mul mass).intervalIntegrable_of_Icc zero_le_one)
  exact fun x hx => mul_le_mul_of_nonneg_right (compare x hx) (sq_nonneg _)

theorem excess_eq (V : ℝ → ℝ) (cv : ContinuousOn V (Icc 0 1)) (θ : ℝ) {f : ℝ → ℝ} (cf : Continuous f) :
    excess V θ f = (∫ x in (0:ℝ)..1, V x*‖f x‖^2) - θ*(∫ x in (0:ℝ)..1, ‖f x‖^2) := by
  have cm := cf.norm.pow 2
  simp only [excess,sub_mul]
  rw [intervalIntegral.integral_sub ((cv.mul cm.continuousOn).intervalIntegrable_of_Icc zero_le_one)
    ((cm.intervalIntegrable 0 1).const_mul _),intervalIntegral.integral_const_mul]

end
end PhysicalPnp.IntervalVariationalIndex
