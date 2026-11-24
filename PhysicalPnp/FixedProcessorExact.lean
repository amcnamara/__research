import PhysicalPnp.FixedProcessorExactCode
import PhysicalPnp.FixedProgramSimulation
import PhysicalPnp.HistoryBoundaryCodedDevice

/-! The fixed stored-program processor has an optimal universal quarter-fault
encoding on 956 binary ports per cell. The same code and transition work for
arbitrary preloaded programs and arbitrarily correlated admissible faults. -/
namespace PhysicalPnp.FixedProcessorExact

open FixedProgram (Cell)
open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (directed Received Distance Universal Trajectory)

def portCode : Cell→Cells 956 := numberedCode ∘ FixedProgramRobust.processorIndex

@[simp] theorem weight (x : Cell) : (portCode x).card=478 := rail_weight _

theorem cell_distance (x y : Cell) (different : x≠y) : directed (portCode x) (portCode y)=240 :=
  exact_distance _ _ (fun h=>different (FixedProgramRobust.processorIndex.injective h))

theorem distance {e s : ℕ} (budget : e+s≤239) : Distance portCode e s := by
  intro x y h
  rw [cell_distance x y h]
  omega

theorem universal {e s : ℕ} (budget : e+s≤239) : Universal portCode e s :=
  (HistoryBoundaryCodeNoise.universal_iff portCode e s).mpr (distance budget)

/-- Minimum width among codes that serve every readout and tolerate total
losses and additions equal to at least one quarter of their own width. -/
theorem least_width : IsLeast {b : ℕ | ∃ (code : Cell→Cells b) (e s : ℕ),
    b≤4*(e+s) ∧ Universal code e s} 956 := by
  refine ⟨⟨portCode,0,239,by decide,universal (by decide)⟩,?_⟩
  rintro b ⟨code,e,s,quarter,good⟩
  exact FixedProgramRobust.necessary code good quarter

/-- At this width no alternative code can tolerate an additional error in
the same directed budget while continuing to serve every readout. -/
theorem budget_iff (e s : ℕ) : (∃ code : Cell→Cells 956, Universal code e s) ↔ e+s≤239 := by
  constructor
  · rintro ⟨code,good⟩
    have h := HistoryBoundaryCodeFraction.plotkin code ((HistoryBoundaryCodeNoise.universal_iff code e s).mp good)
    rw [FixedProgram.cell_count] at h
    omega
  · exact fun good=>⟨portCode,universal good⟩

def step (s : ℕ) := HistoryBoundaryCodeNoise.transition portCode s FixedProgram.rule
def read (s : ℕ) := HistoryBoundaryCodeNoise.read portCode s FixedProgram.hardware.read

theorem preloaded (e s : ℕ) (budget : e+s≤239) (start : ℤ→Cell) (observed : ℕ→ℤ→Cells 956)
    (history : Trajectory e s (portCode ∘ start) (step s) observed) (t : ℕ) (i : ℤ) :
    read s (observed t i)=FixedProgram.hardware.read (evolve FixedProgram.rule start t i) :=
  HistoryBoundaryCodeNoise.observed_evolution portCode (distance budget) FixedProgram.rule start observed history
    FixedProgram.hardware.read t i

theorem verdict (e s : ℕ) (budget : e+s≤239) (D : LocalDevice) (idx : D.State ≃ Fin k)
    (x w : Word) (d : ℕ) (observed : ℕ→ℤ→Cells 956)
    (history : Trajectory e s (portCode ∘ FixedProgram.Cone.seed D idx x w d) (step s) observed) :
    read s (observed (FixedProgram.Cone.deadline k d) 0)=D.read (evolve D.tick (Verification.loadPair D x w) d 0) :=
  (preloaded e s budget _ observed history _ _).trans (FixedProgram.Cone.verdict D idx x w d)

private instance : DecidableEq FixedProgram.hardware.State := inferInstanceAs (DecidableEq Cell)

/-- The checked increasing device and its full damaged alphabet use the same bank. -/
def apparatus {e s : ℕ} (budget : e+s≤239) : LocalDevice :=
  HistoryBoundaryCodedDevice.device FixedProgram.hardware portCode (distance budget)

theorem physical {e s : ℕ} (budget : e+s≤239) {planck : ℝ} (positive : 0<planck) :
    HistoryBoundaryFaultTolerant.Physical (apparatus budget) planck s e :=
  HistoryBoundaryCodedDevice.physical FixedProgram.hardware portCode (distance budget) positive

end PhysicalPnp.FixedProcessorExact
