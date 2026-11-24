import PhysicalPnp.HistoryBoundaryCodeArea
import PhysicalPnp.HistoryBoundaryCodeChecksum
import PhysicalPnp.HistoryBoundaryCodeNoise
import PhysicalPnp.HistoryBoundaryCodeShadow

/-! The area price of allowing one spurious active port or one lost
active port in a cell that must serve every observation and local rule. -/
namespace PhysicalPnp.HistoryBoundaryCodeNoise

open HistoryBoundaryCodeCapacity (Cells faceCost port_budget)

def Fits (q b e s : ℕ) : Prop :=
  ∃ code : Fin q → Cells b, Universal code e s

def FitsArea (q e s : ℕ) (planck face : ℝ) : Prop :=
  ∃ b : ℕ, Fits q b e s ∧ AreaSimulation.Budget (2^b) planck face

theorem packing {q b e s : ℕ} (one : e+s=1) (fits : Fits q b e s) :
    q*b ≤ 2*HistoryBoundaryCodeCapacity.capacity b := by
  obtain ⟨code, works⟩ := fits
  have apart := (universal_iff code e s).mp works
  exact HistoryBoundaryCodeCapacity.shadow_bound code (fun i j ne => one ▸ apart i j ne)

theorem checksum_fits {q b e s : ℕ} (one : e+s=1) (width : 0<b)
    (enough : q*b ≤ HistoryBoundaryCodeCapacity.capacity b) : Fits q b e s := by
  obtain ⟨code, apart⟩ := HistoryBoundaryCodeChecksum.exists_code q b width enough
  exact ⟨code, (universal_iff code e s).mpr (fun i j ne => one ▸ apart i j ne)⟩

theorem hundred_lower {b e s : ℕ} (one : e+s=1) (fits : Fits (2^100) b e s) : 110 ≤ b := by
  obtain ⟨code, works⟩ := fits
  have apart := (universal_iff code e s).mp works
  exact HistoryBoundaryCodeCapacity.one_error_hundred_lower code (fun i j ne => one ▸ apart i j ne)

theorem hundred_upper {e s : ℕ} (one : e+s=1) : Fits (2^100) 111 e s :=
  checksum_fits one (by decide) HistoryBoundaryCodeChecksum.hundred_fits

/-- The remaining one-port gap is common to the single-erasure and
single-insertion channels. Both area claims count every port configuration
as independently admissible in the straight-line embedding. -/
theorem hundred_area {e s : ℕ} (one : e+s=1) {planck face : ℝ} (hp : 0<planck) :
    (FitsArea (2^100) e s planck face → faceCost planck 110 ≤ face) ∧
    (faceCost planck 111 ≤ face → FitsArea (2^100) e s planck face) := by
  constructor
  · rintro ⟨b, fits, budget⟩
    have le := hundred_lower one fits
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (Real.log_nonneg (by norm_num))) hp.le).trans ((port_budget b hp).mp budget)
  · intro area
    exact ⟨111,hundred_upper one,(port_budget 111 hp).mpr area⟩

end PhysicalPnp.HistoryBoundaryCodeNoise
