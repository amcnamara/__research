import PhysicalPnp.FixedProcessorClasses

/-! Calibrate the preparation interface on the same coded processor.
Its ordinary raw loader has an idle instruction line. Each output then
reports its own initially loaded bit for all observation times. -/
namespace PhysicalPnp.FixedProgramRobust

open FixedProgram
open HistoryBoundaryCodeCapacity (Cells)
open HistoryBoundaryCodeNoise (Trajectory)

private def initialWork (x w : Word) : Config :=
  ⟨0,false,fun i => decide (layout x w i = Mark.bit true)⟩

private theorem raw_line (x w : Word) : Verification.loadPair hardware x w =
    line true (fun _=>idle) (initialWork x w) := by
  funext i
  simp [Verification.loadPair,hardware,line,initialWork,eq_comm]

private theorem idle_history (x : Config) (b : Bool) (t : ℕ) :
    ∃ ready, evolve rule (line b (fun _=>idle) x) t = line ready (fun _=>idle) x := by
  induction t with
  | zero => exact ⟨b,rfl⟩
  | succ t ih =>
    obtain ⟨ready,h⟩ := ih
    refine ⟨!ready,?_⟩
    rw [show evolve rule _ (t+1) = tickLine rule (evolve rule _ t) from rfl,h,tick_line]
    simp [issue]

theorem raw_result (x w : Word) (t : ℕ) (i : ℤ) :
    hardware.read (evolve hardware.tick (Verification.loadPair hardware x w) t i) =
      decide (layout x w i = Mark.bit true) := by
  rw [raw_line]
  change hardware.read (evolve rule _ t i) = _
  obtain ⟨_,h⟩ := idle_history (initialWork x w) true t
  rw [h]
  rfl

theorem raw_faults (e s : ℕ) (budget : e+s≤255) (x w : Word)
    (observed : ℕ → ℤ → Cells 1020)
    (allowed : Trajectory e s (portCode ∘ Verification.loadPair hardware x w) (step s) observed)
    (t : ℕ) (i : ℤ) : read s (observed t i) = decide (layout x w i = Mark.bit true) :=
  (preloaded e s budget _ observed allowed t i).trans (raw_result x w t i)

/-- The single end marker for an empty clause list is an ordinary yes
word. Its first bit stays dark at every deadline with the raw loader. -/
theorem empty_file_control (e s : ℕ) (budget : e+s≤255) (observed : ℕ → ℤ → Cells 1020)
    (allowed : Trajectory e s (portCode ∘ Verification.loadPair hardware [false] []) (step s) observed)
    (t : ℕ) : read s (observed t 0) = false ∧ HistoryCNF.BinarySAT [false] := by
  exact ⟨(raw_faults e s budget _ _ observed allowed t 0).trans (by decide),
    (HistoryCNF.serialize_sat_iff ([] : Std.Sat.CNF (Fin 0))).mpr ⟨fun _=>false,rfl⟩⟩

end PhysicalPnp.FixedProgramRobust
