import PhysicalPnp.ShellGridWriter
import PhysicalPnp.ShellSerialClocks
import PhysicalPnp.ShellCursorParameters
import PhysicalPnp.ShellFullEdge

/-! End-to-end deterministic simulation of every fixed finite local table
on a fixed-dimensional cubical shell, starting on the native raw x|w tape.
The same numerical machine constructs the dimensions, writes the geometry,
updates all shell states, and halts with the corner bit. -/

namespace PhysicalPnp.ShellSerial

noncomputable def writerParameters (d : ℕ) (size : Polynomial ℕ) :
    ShellGridWriter.Reg (d+1) → Polynomial ℕ
  | .zero | .digit _ => 0
  | .limit => size+1
  | .address => (size+2)^(d+1)

private theorem writer_positions (d : ℕ) (size : Polynomial ℕ) (n : ℕ) :
    (fun r => (writerParameters d size r).eval n) = ShellGridWriter.positions d (size.eval n) := by
  funext r
  cases r <;> simp [writerParameters, ShellGridWriter.positions, ShellGridWriter.regs, volume]

noncomputable def writerClock (d : ℕ) (size : Polynomial ℕ) : Polynomial ℕ :=
  (size+2)^(d+1)*(5+Polynomial.C (d+1)*(size+2))

theorem writerClock_eq (d : ℕ) (size : Polynomial ℕ) (n : ℕ) :
    (writerClock d size).eval n = ShellGridWriter.allowance d (size.eval n) := by
  simp [writerClock, ShellGridWriter.allowance, volume]

/-- The quantifiers put the machine and its polynomial clock before both
input words. No valid-input, witness-length, or boundary-fit promise is needed. -/
theorem compile (D : Device (d+1) A) [Fintype A] (size time : Polynomial ℕ) :
    ∃ (M : Machine) (clock : Polynomial ℕ), ∀ x w : Word,
      (M.run (M.initial x w) (clock.eval x.length)).control =
        .halt (answer D (size.eval x.length) (time.eval x.length) x w) := by
  classical
  let P := Native.program D
  let W := ShellGridWriter.program D P
  let f := Sum.elim (writerParameters d size) (Native.parameters (d+1) size time)
  let budget := writerClock d size + Native.sweepClock (d+1) size time
  obtain ⟨M,clock,simulate⟩ := ShellCursor.Sizing.compile_parameters f W budget
  refine ⟨M,clock,fun x w => ?_⟩
  let m := size.eval x.length
  let t := time.eval x.length
  let g := Native.grid (d+1) m
  let app := Native.positions g t 0 0 (fun _ => 0)
  let mem := ShellGridWriter.memory D m x w
  have encoded : Native.Encoded m false (load D x w) mem :=
    Native.prepared_of_layout m (load D x w) mem (ShellGridWriter.memory_at D x w)
  obtain ⟨u, hu, ls, written⟩ := ShellGridWriter.prepare D P m x w app
  obtain ⟨out, swept⟩ := Native.prepared D x w m t mem encoded
  have full := written.join (ShellGridWriter.body_path D P x w ls swept)
  apply simulate x w (u+Native.ticks (d+1) m t) _ (ShellCursor.Sizing.pack ls out)
  · simpa only [budget, Polynomial.eval_add, writerClock_eq, Native.sweepClock_eq, m, t]
      using Nat.add_le_add_right hu (Native.ticks (d+1) m t)
  · have pos : (fun r => (f r).eval x.length) =
        Sum.elim (ShellGridWriter.positions d m) app := by
      funext r
      cases r with
      | inl i => exact congrFun (writer_positions d size x.length) i
      | inr i => exact congrFun (Native.parameters_eq (d+1) size time x.length) i
    rw [pos]
    exact full

theorem shellP_iff (d : ℕ) (L : Language) : ShellP d L ↔ InP L := by
  constructor
  · rintro ⟨k,D,size,time,spec⟩
    obtain ⟨M,clock,runs⟩ := compile D size time
    refine ⟨M,clock,fun x => ?_⟩
    rw [runs, spec]
  · exact p_to_shell d L

theorem shellNP_iff (d : ℕ) (L : Language) : ShellNP d L ↔ InNP L := by
  constructor
  · rintro ⟨k,D,s,size,time,spec⟩
    obtain ⟨M,clock,runs⟩ := compile D size time
    refine ⟨M,s,clock,fun x w _ => ⟨_,runs x w⟩,fun x => (spec x).trans ?_⟩
    apply exists_congr
    intro w
    apply and_congr_right
    intro _
    rw [runs]
    exact ⟨congrArg Control.halt, Control.halt.inj⟩
  · exact np_to_shell d L

theorem classes_equal_iff (d : ℕ) :
    (∀ L : Language, ShellP d L ↔ ShellNP d L) ↔ PEqualsNP := by
  simp only [shellP_iff, shellNP_iff, PEqualsNP]

theorem sat_iff (d : ℕ) : ShellP d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (shellP_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

/-- An ordinary separation via these classical shells must defeat every
fixed table and pair of polynomial size/time parameters on some raw word. -/
theorem separation_iff (d : ℕ) :
    ¬PEqualsNP ↔ ∀ (k : ℕ) (D : Device (d+2) (Fin k)) (size time : Polynomial ℕ),
      ∃ x : Word, answer D (size.eval x.length) (time.eval x.length) x [] ≠
        HistoryCNF.binarySATLanguage x := by
  classical
  rw [← sat_iff d]
  simp only [ShellP]
  push_neg
  rfl

end PhysicalPnp.ShellSerial
