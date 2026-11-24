import PhysicalPnp.PermutationPrimitiveSignal
import PhysicalPnp.TourSwitchClauseAverages

/-! Born weight of the primitive-frequency measurement for the actual CNF
permutation. The preparation may have arbitrary coherent correlations
between the controls, sites, and an additional idle finite register. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat
open PrimitiveSignal (sectorWeight lineWeight modes allPrimitive)
open scoped InnerProductSpace
noncomputable section

variable {R : Type*} [Fintype R]

abbrev SignalState (F : CNF (Fin n)) (R : Type*) [Fintype R] :=
  PrimitiveSignal.State (Fin n → Bool) (Site (slots F) F.length) R

def primitiveWeight (F : CNF (Fin n)) (ψ : SignalState F R) : ℝ :=
  lineWeight (allPrimitive (program (slots F) F)) ψ

private theorem accepts_sector (F : CNF (Fin n)) (a : Fin n → Bool)
    (cycle : (program (slots F) F a).IsCycleOn Set.univ) : a∈models F := by
  simpa [models] using (full_cycle_iff F a).1 cycle

theorem pure_bound (F : CNF (Fin n)) (ψ : SignalState F R) :
    primitiveWeight F ψ ≤ ∑ a∈models F,sectorWeight ψ a :=
  PrimitiveSignal.primitive_bound _ _ (accepts_sector F) ψ

theorem pure_root (F : CNF (Fin n)) (z : ℂ) (primitive : IsPrimitiveRoot z (states (slots F) F.length))
    (ψ : SignalState F R) :
    lineWeight (modes (program (slots F) F) z) ψ ≤ ∑ a∈models F,sectorWeight ψ a :=
  PrimitiveSignal.root_bound _ z (by simpa only [site_card] using primitive) _ (accepts_sector F) ψ

theorem pure_overlap (F : CNF (Fin n)) (z : ℂ) (primitive : IsPrimitiveRoot z (states (slots F) F.length))
    (φ ψ : SignalState F R)
    (wave : PermutationPrimitiveWave.IsWave (PrimitiveSignal.joint (program (slots F) F)) z (fun i=>φ i))
    (unit : ‖φ‖=1) : ‖⟪φ,ψ⟫_ℂ‖^2 ≤ ∑ a∈models F,sectorWeight ψ a :=
  PrimitiveSignal.overlap_bound _ z (by simpa only [site_card] using primitive) _ (accepts_sector F) φ ψ wave unit

theorem normalized_sectors (F : CNF (Fin n)) (ψ : SignalState F R) (unit : ‖ψ‖=1) :
    ∑ a,sectorWeight ψ a=1 := by rw [PrimitiveSignal.sum_sectors,unit,one_pow]

/-- A cap on the control marginal suffices; the conditional site and
ancilla vectors may depend on their setting. -/
theorem pure_capped (F : CNF (Fin n)) (ψ : SignalState F R) (K : ℝ)
    (cap : ∀ a∈models F,sectorWeight ψ a≤K/(2:ℝ)^n) :
    primitiveWeight F ψ ≤ K*((models F).card:ℝ)/(2:ℝ)^n := by
  apply (pure_bound F ψ).trans
  calc ∑ a∈models F,sectorWeight ψ a ≤ ∑ _a∈models F,K/(2:ℝ)^n := Finset.sum_le_sum cap
    _ = K*((models F).card:ℝ)/(2:ℝ)^n := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem unique_flat (F : CNF (Fin n)) (ψ : SignalState F R) (unique : (models F).card=1)
    (flat : ∀ a,sectorWeight ψ a≤1/(2:ℝ)^n) : primitiveWeight F ψ ≤ 1/(2:ℝ)^n := by
  simpa [unique] using pure_capped F ψ 1 (fun a _=>flat a)

end
end PhysicalPnp.TourSwitchClauseRouter
