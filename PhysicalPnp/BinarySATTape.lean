import PhysicalPnp.BinarySATMembership

/-! Execute the very same single-head table using its structured finite
symbols and states, without enumerating their numerical state identifiers. -/
namespace PhysicalPnp.BinarySATTape

open private core from PhysicalPnp.BinarySATWindows
open private sweeper from PhysicalPnp.BinarySATCursors
open private readControl from PhysicalPnp.ConeLoaderTable

private def table := BinarySATSweep.table (sweeper (core BinarySATProgram.program))

/-- A live state reports none. This evaluator only inspects one tape symbol on
each transition. All finite instruction dispatch, copying and walks run here. -/
def observe (x w : Word) (t : ℕ) : Option Bool :=
  ((table.run (table.initialPair x w) t).ctrl).elim (fun _ => none) some

private def numerical (c : Control q) : Option Bool := match c with
  | .live _ => none
  | .halt b => some b

private theorem run_read (P : ConeLoader.Table Q A) (states : Q ≃ Fin k) (alphabet : A ≃ Fin n)
    (x w : Word) (t : ℕ) :
    ((P.run (P.initialPair x w) t).ctrl).elim (fun _ => none) some =
      numerical (((P.machine states alphabet).run ((P.machine states alphabet).initial x w) t).control) := by
  have h := congrArg ConeLoader.Frame.ctrl
    (P.view_run states alphabet ((P.machine states alphabet).initial x w) t)
  rw [P.view_initial_pair] at h
  change readControl P states ((P.machine states alphabet).run ((P.machine states alphabet).initial x w) t).control =
    (P.run (P.initialPair x w) t).ctrl at h
  rw [← h]
  cases ((P.machine states alphabet).run ((P.machine states alphabet).initial x w) t).control <;> rfl

theorem observe_eq (x w : Word) (t : ℕ) : observe x w t =
    numerical ((BinarySATMembership.verifier.run (BinarySATMembership.verifier.initial x w) t).control) := by
  unfold observe BinarySATMembership.verifier BinarySATWindows.machine BinarySATCursors.machine BinarySATSweep.machine
  apply run_read

theorem at_clock (x w : Word) (short : w.length≤x.length) :
    observe x w (BinarySATMembership.clock.eval x.length) = some (BinarySATVerifier.accepts x w) := by
  rw [observe_eq,BinarySATMembership.verifies x w short]
  rfl

end PhysicalPnp.BinarySATTape
