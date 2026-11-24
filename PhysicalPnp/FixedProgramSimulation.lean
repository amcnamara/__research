import PhysicalPnp.FixedProgramCone
import PhysicalPnp.FixedProgramRobust

/-! One fixed physical rule for all finite source alphabets, source
programs, paired inputs and requested deadlines. The initial image includes
a public instruction tape for the dimensions and deadline, and separately
addressed data bits for the source tables and raw marks. -/
namespace PhysicalPnp.FixedProgramRobust

open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Received Trajectory)
open PhysicalPnp.FixedProgram (Cone.seed Cone.deadline)

theorem clean_history (e s : ℕ) (start : ℤ→Cells 1020) :
    Trajectory e s start (step s) (evolve (step s) start) := by
  have refl (x : Cells 1020) : Received e s x x := by
    simp [Received,HistoryBoundaryCodeNoise.directed]
  exact ⟨fun _=>refl _,fun _ _=>refl _⟩

/-- Whatever the coordinated legal faults on the loaded physical line,
one and the same increasing rule and site-zero readout handle every case. -/
theorem verdict (e s : ℕ) (quarter : e+s≤255) (D : LocalDevice) (index : D.State ≃ Fin k)
    (x w : Word) (d : ℕ) (observed : ℕ→ℤ→Cells 1020)
    (history : Trajectory e s (portCode ∘ FixedProgram.Cone.seed D index x w d) (step s) observed) :
    read s (observed (FixedProgram.Cone.deadline k d) 0)=
      D.read (evolve D.tick (Verification.loadPair D x w) d 0) :=
  (preloaded e s quarter _ observed history _ _).trans (FixedProgram.Cone.verdict D index x w d)

end PhysicalPnp.FixedProgramRobust
