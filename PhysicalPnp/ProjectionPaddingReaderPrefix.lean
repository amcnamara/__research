import PhysicalPnp.ProjectionPaddingReaders

/-! A diagnostic for description prefixes. When every packed record in a
prefix decodes to the empty clock the single observable tick is dark,
whatever the transition table. The first two special indices have their
own proved constant answers. -/
namespace PhysicalPnp.ProjectionPaddingReaders

open OraclePhysical

private theorem first_tick (M : Machine) (x : Word) : M.device.output x 1=false := by
  simp only [LocalDevice.output,M.device_start]
  change (M.network (M.initial x []) (0+1) 0).2=false
  rw [M.signal_step,M.emits_encoded]
  simp [Machine.network,Machine.run,Machine.initial,evolve]

theorem empty_clock (i : ℕ) (empty : terms i=[]) (x : Word) : reader i x=false := by
  rw [read_eq,horizon,empty]
  exact first_tick (machine i) x

def darkPrefix (length_ : ℕ) := (List.range length_).all (fun j=>(terms (j+2)).isEmpty)

/-- The executable diagnostic tests a clock once per code. Passing proves
an equality of languages on all words for the entire indicated prefix. -/
theorem prefix_answers (length_ : ℕ) (checked : darkPrefix length_=true) (i : Fin (length_+2)) (x : Word) :
    reader i.val x=decide (i.val=0) := by
  rcases i with ⟨i,lt⟩
  rcases i with _ | _ | j
  · simp
  · simp
  · have hi : j∈List.range length_ := List.mem_range.mpr (by omega)
    have clock := List.all_eq_true.mp checked j hi
    have empty : terms (j+2)=[] := List.isEmpty_iff.mp clock
    simpa using empty_clock (j+2) empty x

end PhysicalPnp.ProjectionPaddingReaders
