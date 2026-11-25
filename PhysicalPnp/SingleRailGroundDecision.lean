import PhysicalPnp.SingleRailSAT
import PhysicalPnp.WiringFourLevelGround
import PhysicalPnp.HistoryWriterReduction

/-! An end-to-end energy decision on all ordinary source words. The native
P criterion concerns the work of obtaining the threshold answer from that
word. Static query counts and output lengths are different resources. -/
namespace PhysicalPnp.SingleRailSAT

open SharingCircle (rot)
open WiringIntegerGround

def fourEnergy (w : Word) := FiniteDevice.minimum (rot _) (program w) (reference_rows w) (reference_range w)

theorem source_gap (w : Word) :
    (HistoryCNF.BinarySAT w → 3*(fourEnergy w:ℤ)=stations w) ∧
    (¬HistoryCNF.BinarySAT w → (stations w:ℤ)+6≤3*(fourEnergy w:ℤ)) := by
  have h := FiniteDevice.minimum_gap (rot _) (program w) (reference_rows w) (reference_range w)
  have same := file_iff w
  rw [file_eq] at same
  exact ⟨fun yes => h.1 (same.mpr yes),fun no => h.2 (fun yes => no (same.mp yes))⟩

/-- The four-state machine has a concrete (exponential) finite evaluator. -/
def energyDecision (w : Word) : Bool := decide (3*fourEnergy w=stations w)

theorem decision_correct (w : Word) : energyDecision w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [energyDecision,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  have gap := source_gap w
  constructor
  · intro equal
    by_contra no
    have bad := gap.2 no
    omega
  · intro yes
    exact_mod_cast gap.1 yes

theorem inP_iff : InP energyDecision ↔ PEqualsNP := by
  rw [show energyDecision=HistoryCNF.binarySATLanguage from funext decision_correct]
  exact HistoryWriter.Reduction.raw_sat_iff

theorem physical_reading (w : Word) (reading : ℝ) (error : |reading-(fourEnergy w:ℝ)|<1) :
    reading<(stations w:ℝ)/3+1 ↔ HistoryCNF.BinarySAT w := by
  obtain ⟨a,b⟩ := abs_lt.mp error
  obtain ⟨yes,no⟩ := source_gap w
  by_cases sat : HistoryCNF.BinarySAT w
  · have hit : 3*(fourEnergy w:ℝ)=stations w := by exact_mod_cast yes sat
    exact ⟨fun _ => sat,fun _ => by linarith⟩
  · have miss : (stations w:ℝ)+6≤3*(fourEnergy w:ℝ) := by exact_mod_cast no sat
    exact ⟨fun low => by exfalso; linarith,fun h => (sat h).elim⟩

theorem continuous_control (w : Word) :
    WiringNinePhase.Affine ℝ (rot _) (program w) (fun _ => 1/3) ∧
    energy (fun _ : Fin (stations w) => (1/3:ℝ))=(stations w:ℝ)/9 ∧
    ∀ x : Fin (stations w) → ℝ, WiringNinePhase.Affine ℝ (rot _) (program w) x →
      (stations w:ℝ)/9≤energy x := by
  obtain ⟨ok,level⟩ := uniform (rot _) (program w)
  exact ⟨ok,level,fun x h => (continuous_minimum (rot _) (program w) x h).1⟩

/-- This transfer separately states the uniform fresh-tape writer hypothesis
when a solver is only promised to work on already-mounted canonical files. -/
theorem from_image_solver (D : Language) (writer : MachineReduction.Writes file) (fast : InP D)
    (correct : ∀w, D (file w)=true ↔ HistoryCNF.BinarySAT (file w)) : PEqualsNP := by
  apply HistoryWriter.Reduction.raw_sat_iff.mp
  have agree : HistoryCNF.binarySATLanguage=D ∘ file := by
    funext w
    exact Bool.eq_iff_iff.mpr ((HistoryCNF.binarySATLanguage_correct w).trans
      ((file_iff w).symm.trans (correct w).symm))
  rw [agree]
  exact MachineReduction.pullback file writer fast

end PhysicalPnp.SingleRailSAT
