import PhysicalPnp.ShellFullCompiler
import PhysicalPnp.ShellMeasuredSizingPair
import PhysicalPnp.MachineReduction

/-! The side and observation time can be two numbers computed separately
from the actual raw input and certificate. The simulator runs both selectors,
constructs the address layout from the first output, preserves the second
and simulates the same physical device. -/
namespace PhysicalPnp.ShellSerial.Measured

open ShellCursor ShellMeasuredInput
open private writer_positions from PhysicalPnp.ShellFullCompiler
open private tabulate memory from PhysicalPnp.ShellCursorParameters

private abbrev Reg (d : ℕ) := ShellGridWriter.Reg (d+1) ⊕ Native.Reg (d+1)
private def timeReg (d : ℕ) : Reg d := .inr .limit
private def app (D : Device (d+1) A) := ShellGridWriter.program D (Native.program D)

private def positions (d m t : ℕ) : Reg d → ℕ :=
  Sum.elim (ShellGridWriter.positions d m) (Native.positions (Native.grid (d+1) m) t 0 0 (fun _ => 0))

private noncomputable def params (d : ℕ) : Reg d → Polynomial ℕ :=
  Sum.elim (writerParameters d Polynomial.X) (Native.parameters (d+1) Polynomial.X 0)

private noncomputable def requests (d : ℕ) :=
  (Finset.univ : Finset (Reg d)).toList.map (fun r => (r,params d r))

private theorem ready (D : Device (d+1) A) (m t : ℕ) :
    Sizing.withSizes id m (setPosition (initial (app D)) (timeReg d) t) (requests d) =
      (⟨positions d m t,fun _ => none⟩ : Bank (Reg d) (ShellGridWriter.Square (d+1) A)) := by
  let b := setPosition (initial (app D)) (timeReg d) t
  apply congrArg₂ Bank.mk
  · funext r
    have vals := tabulate b (params d) m (Finset.univ : Finset (Reg d)).toList (Finset.nodup_toList _) r
    simp only [Finset.mem_toList,Finset.mem_univ,if_true] at vals
    change (Sizing.withSizes id m b (requests d)).pos r = _
    refine vals.trans ?_
    cases r with
    | inl i =>
      simpa [b,setPosition,initial,timeReg,Function.update_apply,positions,params] using
        congrFun (writer_positions d Polynomial.X m) i
    | inr i =>
      have eq := congrFun (Native.parameters_eq (d+1) Polynomial.X 0 m) i
      cases i <;> simpa [b,setPosition,initial,timeReg,Function.update_apply,positions,params,
        Native.positions] using eq
  · exact memory b m (requests d)

private theorem execute (D : Device (d+1) A) (m t : ℕ) (x w : Word) :
    ∃ u ≤ ShellGridWriter.allowance d m+Native.ticks (d+1) m t, ∃ out,
      Path (app D) x w (.inl (app D).start) ⟨positions d m t,fun _ => none⟩
        u (.inr (answer D m t x w)) out := by
  let P := Native.program D
  let g := Native.grid (d+1) m
  let mem := ShellGridWriter.memory D m x w
  have encoded : Native.Encoded m false (load D x w) mem :=
    Native.prepared_of_layout m (load D x w) mem (ShellGridWriter.memory_at D x w)
  obtain ⟨u,hu,ls,written⟩ := ShellGridWriter.prepare D P m x w
    (Native.positions g t 0 0 (fun _ => 0))
  obtain ⟨out,swept⟩ := Native.prepared D x w m t mem encoded
  exact ⟨_,Nat.add_le_add_right hu _,_,written.join (ShellGridWriter.body_path D P x w ls swept)⟩

private noncomputable def budget (d : ℕ) (pc pt : Polynomial ℕ) :=
  (ShellCursor.Measured.cost (requests d)).comp pc + writerClock d pc + Native.sweepClock (d+1) pc pt

private theorem enough (d n m t : ℕ) (pc pt : Polynomial ℕ) (hm : m ≤ pc.eval n) (ht : t ≤ pt.eval n) :
    (ShellCursor.Measured.cost (requests d)).eval m +
      (ShellGridWriter.allowance d m+Native.ticks (d+1) m t) ≤ (budget d pc pt).eval n := by
  rw [budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_comp,writerClock_eq,Native.sweepClock_eq,
    Nat.add_assoc]
  apply Nat.add_le_add (MachineReduction.mono _ hm)
  unfold ShellGridWriter.allowance Native.ticks Native.roundCost volume
  gcongr

/-- The same machine handles every numerical pair returned by the two
selectors on the two original words. No promised file layout is needed. -/
theorem compile (D : Device (d+1) A) [Fintype A] (C T : Machine) (pc pt : Polynomial ℕ) :
    ∃ (M : Machine) (clock : Polynomial ℕ), ∀ (x w : Word) (m t : ℕ),
      Measures C x w (pc.eval x.length) m → Measures T x w (pt.eval x.length) t →
      (M.run (M.initial x w) (clock.eval x.length)).control = .halt (answer D m t x w) := by
  let req := requests d
  let P := app D
  let W := ShellCursor.Measured.wrapper req P
  obtain ⟨M,sim⟩ := ShellMeasuredInput.compile_pair C T (ShellCursor.Measured.source req)
    (ShellCursor.Measured.app req (timeReg d)) (Ne.symm (ShellCursor.Measured.separate req (timeReg d)))
    W pc pt (budget d pc pt)
  refine ⟨M,ShellCursor.clock (pc+pt+budget d pc pt),fun x w m t hC hT => ?_⟩
  obtain ⟨u,hu,setup⟩ := ShellCursor.Measured.prepare_pair req P (timeReg d) x w m t
  obtain ⟨v,hv,out,run⟩ := execute D m t x w
  have body := ShellCursor.Measured.body_path req P x w m run
  rw [show Sizing.withSizes id m (setPosition (initial P) (timeReg d) t) req = _ from ready D m t] at setup
  exact sim x w m t (u+v) _ _ hC hT ((Nat.add_le_add hu hv).trans
    (enough d x.length m t pc pt (value_le hC) (value_le hT))) (setup.join body)

end PhysicalPnp.ShellSerial.Measured
