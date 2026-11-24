import PhysicalPnp.FixedProcessorExact
import PhysicalPnp.FixedProcessorLoader
import PhysicalPnp.HistoryBoundaryCodeArea

/-! Ordinary language classes and the sharp face area at the 956-port
representation of the stored-program processor. The area assumption counts
all raw port configurations on the scalable rod. -/
namespace PhysicalPnp.FixedProcessorExact

open FixedProgram.Cone (seed deadline)
open HistoryBoundaryCodeCapacity (Cells faceCost port_budget)
open HistoryBoundaryCodeNoise (Universal Trajectory Received)

def Observes (e s : ℕ) (D : LocalDevice) (idx : D.State ≃ Fin k) (x w : Word) (d : ℕ) (b : Bool) : Prop :=
  ∀ history : ℕ → ℤ → Cells 956,
    Trajectory e s (portCode ∘ seed D idx x w d) (step s) history → read s (history (deadline k d) 0) = b

theorem same_observation (e s : ℕ) (budget : e+s ≤ 239) (D : LocalDevice) (idx : D.State ≃ Fin k)
    (x w : Word) (d : ℕ) (b : Bool) :
    Observes e s D idx x w d b ↔ FixedProgramRobust.Observes e s D idx x w d b := by
  rw [FixedProgramRobust.observes_iff e s (by omega)]
  constructor
  · intro h
    let start := portCode ∘ seed D idx x w d
    have self (a : Cells 956) : Received e s a a := by simp [Received,HistoryBoundaryCodeNoise.directed]
    have legal : Trajectory e s start (step s) (evolve (step s) start) := ⟨fun _=>self _,fun _ _=>self _⟩
    exact (verdict e s budget D idx x w d _ legal).symm.trans (h _ legal)
  · intro good observed legal
    exact (verdict e s budget D idx x w d observed legal).trans good

def PreparedP (e s : ℕ) (L : Language) : Prop := ∃ (D : LocalDevice) (k : ℕ) (idx : D.State ≃ Fin k)
    (p : Polynomial ℕ), ∀ x : Word, Observes e s D idx x [] (p.eval x.length) (L x)

def PreparedNP (e s : ℕ) (L : Language) : Prop := ∃ (D : LocalDevice) (k : ℕ) (idx : D.State ≃ Fin k)
    (b p : Polynomial ℕ), ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ b.eval x.length ∧
      Observes e s D idx x w (p.eval x.length) true

theorem classes (e s : ℕ) (budget : e+s≤239) (L : Language) :
    (PreparedP e s L ↔ InP L) ∧ (PreparedNP e s L ↔ InNP L) := by
  have dec := FixedProgramRobust.preparedP_iff e s (by omega) L
  have cert := FixedProgramRobust.preparedNP_iff e s (by omega) L
  unfold FixedProgramRobust.PreparedP at dec
  unfold FixedProgramRobust.PreparedNP at cert
  simpa only [PreparedP,PreparedNP,same_observation e s budget] using And.intro dec cert

theorem sat_iff (e s : ℕ) (budget : e+s≤239) :
    PreparedP e s HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (classes e s budget _).1.trans HistoryWriter.Reduction.raw_sat_iff

theorem area_iff {planck face : ℝ} (positive : 0 < planck) :
    (∃ (b e s : ℕ) (code : FixedProgram.Cell → Cells b), b≤4*(e+s) ∧ Universal code e s ∧
      AreaSimulation.Budget (2^b) planck face) ↔ faceCost planck 956 ≤ face := by
  constructor
  · rintro ⟨b,e,s,code,quarter,all,available⟩
    have bound := least_width.2 (show b ∈ {b : ℕ | ∃ (code : FixedProgram.Cell → Cells b) (e s : ℕ),
      b≤4*(e+s) ∧ Universal code e s} from ⟨code,e,s,quarter,all⟩)
    have cost := (port_budget b positive).mp available
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound)
      (Real.log_nonneg (by norm_num))) positive.le).trans cost
  · intro room
    exact ⟨956,0,239,portCode,by decide,universal (by decide),(port_budget _ positive).mpr room⟩

end PhysicalPnp.FixedProcessorExact
