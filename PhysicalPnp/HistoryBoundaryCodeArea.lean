import PhysicalPnp.HistoryBoundaryCodeCapacity
import PhysicalPnp.HistoryBoundaryOrderedArea

/-! The least face area compatible with a universal monotone cell code
and the rod entropy budget. All b binary physical coordinates can vary
independently. The code must serve every readout and every local table. -/
namespace PhysicalPnp.HistoryBoundaryCodeCapacity

open AreaSimulation (Budget)

/-- Area per lattice face, in the same units as the positive Planck area. -/
noncomputable def faceCost (planck : ℝ) (b : ℕ) := planck * ((b : ℝ) * Real.log 2)

theorem port_budget (b : ℕ) {planck face : ℝ} (hp : 0<planck) :
    Budget (2^b) planck face ↔ faceCost planck b ≤ face := by
  rw [AreaSimulation.budget_iff (pow_pos (by decide) _) hp,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,faceCost]

/-- Necessary and sufficient in this physical record model. An attaining
code uses the middle layer of the least possible binary width. -/
theorem area_iff (q : ℕ) {planck face : ℝ} (hp : 0<planck) :
    (∃ b : ℕ, (∃ code : Fin q → Cells b, Universal code) ∧ Budget (2^b) planck face) ↔
      faceCost planck (coordinates q) ≤ face := by
  constructor
  · rintro ⟨b,coded,cap⟩
    have small := (universal_coordinates q b).mp coded
    have area := (port_budget b hp).mp cap
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small)
      (Real.log_nonneg (by norm_num))) hp.le).trans area
  · intro area
    exact ⟨_,(universal_coordinates q _).mpr le_rfl,(port_budget _ hp).mpr area⟩

theorem hundred_bit_area {planck face : ℝ} (hp : 0<planck) :
    (∃ b : ℕ, (∃ code : Fin (2^100) → Cells b, Universal code) ∧ Budget (2^b) planck face) ↔
      planck*(104*Real.log 2) ≤ face := by
  rw [area_iff _ hp,hundred_bits,faceCost]
  norm_num

end PhysicalPnp.HistoryBoundaryCodeCapacity
