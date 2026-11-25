import PhysicalPnp.RingTapeRelabel
import PhysicalPnp.RingTapeScheduleRows
import PhysicalPnp.RingTapeTriplesWriter

/-! The native source front end and triple writer produce exactly the sequence of
unary fields consumed by the cyclic station scheduler. -/
namespace PhysicalPnp.RingTapeRelabel

theorem field_bytes (F : LocalReferenceSpin.Formula n) :
    RingTapeTriples.bytes F=RingTapeSchedule.bytes (RingTapeTriples.rows F) := source_fields F

theorem scheduler_input (w : Word) : RingTapeTriples.raw w=
    RingTapeSchedule.bytes (RingTapeTriples.rows (WiringSATTriples.source w).formula) := field_bytes _

theorem scheduler_writes : MachineReduction.Writes
    (fun w=>RingTapeSchedule.bytes (RingTapeTriples.rows (WiringSATTriples.source w).formula)) := by
  rw [←funext scheduler_input]
  exact RingTapeTriples.raw_writes

end PhysicalPnp.RingTapeRelabel
