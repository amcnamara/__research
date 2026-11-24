import PhysicalPnp.FixedProgramCpu
import PhysicalPnp.HistoryBoundaryQuarterCode
import PhysicalPnp.HistoryBoundaryOrderedClasses
import Mathlib.Tactic.DeriveEncodable

/-! One fixed 1020-port device implements the stored-program processor
for every preloaded instruction and data tape. Its loss threshold is chosen
once for a specified split of the quarter-width error budget. -/
namespace PhysicalPnp.FixedProgramRobust

open FixedProgram (Cell)
open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Received Distance Universal Trajectory)

deriving instance Encodable for FixedProgram.Move, FixedProgram.Op, FixedProgram.Cmd

def processorIndex : Cell ≃ Fin 240 :=
  Encodable.fintypeEquivFin.trans (finCongr FixedProgram.cell_count)

def portCode : Cell → Cells 1020 :=
  HistoryBoundaryQuarterCode.numberedCode (k:=8) (by decide : 240≤2^8) ∘ processorIndex

theorem distance {e s : ℕ} (budget : e+s≤255) : Distance portCode e s := by
  have sep := (HistoryBoundaryCodeNoise.universal_iff _ e s).mp
    (HistoryBoundaryQuarterCode.numbered_universal (k:=8) (by decide : 240≤2^8) budget)
  exact fun i j ne=>sep (processorIndex i) (processorIndex j) (fun h=>ne (processorIndex.injective h))

def step (s : ℕ) := HistoryBoundaryCodeNoise.transition portCode s FixedProgram.rule
def read (s : ℕ) := HistoryBoundaryCodeNoise.read portCode s FixedProgram.hardware.read

theorem preloaded (e s : ℕ) (budget : e+s≤255) (start : ℤ→Cell)
    (observed : ℕ→ℤ→Cells 1020)
    (hist : Trajectory e s (portCode ∘ start) (step s) observed) (t : ℕ) (i : ℤ) :
    read s (observed t i)=FixedProgram.hardware.read (evolve FixedProgram.rule start t i) :=
  HistoryBoundaryCodeNoise.observed_evolution portCode (distance budget) FixedProgram.rule
    start observed hist FixedProgram.hardware.read t i

private theorem undamaged (e s : ℕ) (x : Cells b) : Received e s x x := by
  simp [Received,HistoryBoundaryCodeNoise.directed]

def apparatus (s : ℕ) (small : s≤255) : LocalDevice where
  State := Cells 1020
  tick := step s
  read := read s
  load o m := portCode (FixedProgram.hardware.load o m)
  quiescent := by
    have sep := distance (e:=0) (s:=s) (by simpa using small)
    exact (HistoryBoundaryCodeNoise.transition_received portCode sep FixedProgram.rule
      _ _ _ _ _ _ (undamaged ..) (undamaged ..) (undamaged ..)).trans
      (congrArg portCode FixedProgram.hardware.quiescent)

set_option maxRecDepth 4096 in
def order (s : ℕ) (small : s≤255) : HistoryBoundaryOrderedLift.BitOrder (apparatus s small) where
  Port := Fin 1020
  finite := inferInstance
  encode := Equiv.refl _
  gate := fun l m r => HistoryBoundaryCodeNoise.increasing_transition portCode s FixedProgram.rule l m r
  read := by
    intro a b sub hit
    exact HistoryBoundaryCodeNoise.upward_read portCode s FixedProgram.hardware.read (x:=a) (y:=b) sub hit

/-- The general quarter-width obstruction gives a separate lower bound for
240 states. The 1020-port subcode grants an eight-bit address to each state. -/
theorem necessary {b e s : ℕ} (code : Cell→Cells b) (all_ : Universal code e s)
    (quarter : b≤4*(e+s)) : 956≤b := by
  have upper:=HistoryBoundaryCodeFraction.quarter_width code
    ((HistoryBoundaryCodeNoise.universal_iff code e s).mp all_) quarter
  rw [FixedProgram.cell_count] at upper
  omega

end PhysicalPnp.FixedProgramRobust
