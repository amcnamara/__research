import PhysicalPnp.SingleRailGroundDecision
import PhysicalPnp.WiringSoftGroundPacking
import PhysicalPnp.WiringSoftGroundReal

/-! The ordinary source language encoded by the minimum of an unconstrained
one-bit-per-station energy with unit row penalties. The only couplings needed
by its expansion are within the three ports of each row. -/
namespace PhysicalPnp.SingleRailSAT.Spin

open SharingCircle (rot)
open WiringSoftGround (energy bits)
open WiringSoftGround.Packing (ground)

def minimum (w : Word) : ℤ := ground (rot _) (program w)

theorem gap (w : Word) :
    (HistoryCNF.BinarySAT w → 3*minimum w=(stations w:ℤ)) ∧
    (¬HistoryCNF.BinarySAT w → (stations w:ℤ)+6≤3*minimum w) := by
  have sat := WiringSoftGround.Packing.sat_iff (rot _) (program w)
  have same := file_iff w
  rw [file_eq] at same
  refine ⟨fun yes => sat.mpr (same.mpr yes),?_⟩
  intro no
  obtain ⟨a,hit⟩ := WiringSoftGround.Packing.ground_attained (rot _) (program w)
  let m := 70*(WiringSATTriples.board w).length
  have count : stations w=3*m := by unfold stations m;omega
  have misses := WiringSoftGround.gap_at (rot _) (program w) count (fun y => no (same.mp y)) (bits a)
  rw [hit] at misses
  have cast : (stations w:ℤ)=3*(m:ℤ) := by exact_mod_cast count
  unfold minimum
  omega

def decision (w : Word) : Bool := decide (3*minimum w=(stations w:ℤ))

theorem decision_correct (w : Word) : decision w = HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [decision,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  have threshold := WiringSoftGround.Packing.sat_iff (rot _) (program w)
  have same := file_iff w
  rw [file_eq] at same
  exact threshold.trans same

theorem inP_iff : InP decision ↔ PEqualsNP := by
  rw [show decision=HistoryCNF.binarySATLanguage from funext decision_correct]
  exact HistoryWriter.Reduction.raw_sat_iff

theorem readout (w : Word) (v : ℝ) (error : |v-(minimum w:ℝ)|<1) :
    v<(stations w:ℝ)/3+1 ↔ HistoryCNF.BinarySAT w := by
  obtain ⟨lo,hi⟩ := abs_lt.mp error
  by_cases yes : HistoryCNF.BinarySAT w
  · have exact_ : 3*(minimum w:ℝ)=stations w := by exact_mod_cast (gap w).1 yes
    exact ⟨fun _ => yes,fun _ => by linarith⟩
  · have missed : (stations w:ℝ)+6≤3*(minimum w:ℝ) := by exact_mod_cast (gap w).2 yes
    exact ⟨fun h => by exfalso;linarith,fun h => (yes h).elim⟩

theorem continuous_control (w : Word) (x : Fin (stations w) → ℝ) :
    (stations w:ℝ)/10≤energy (rot _) (program w) x ∧
      (energy (rot _) (program w) x=(stations w:ℝ)/10 ↔ x=fun _ => 3/10) :=
  WiringSoftGround.RealModel.minimum _ _ _

end PhysicalPnp.SingleRailSAT.Spin
