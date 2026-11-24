import PhysicalPnp.PaddedOracleNative

/-! An ordinary machine uses the very same work tape and can pass
unmodified through the oracle machine's run without issuing a query.
Consequently an ordinary polynomial-time implementation of a memory
representing all its relative verifier languages implies ordinary P = NP. -/
namespace PhysicalPnp.PaddedOracle

open OraclePhysical

def silent (M : PhysicalPnp.Machine) : Native.Code where
  extraStates := M.extraStates
  workSymbols := M.workSymbols
  transition q _ _ a :=
    let step := M.transition q a
    .step false false step.move step.write .keep step.control

private def lift (M : PhysicalPnp.Machine) (x w : Word) (c : M.Config) : Native.Config (silent M) :=
  ⟨c.pos,c.control,c.tape,x,w,[]⟩

private theorem first_step (M : PhysicalPnp.Machine) (c : M.Config) (t : ℕ) :
    M.run (M.step c) t = M.run c (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg M.step ih

private theorem silent_run (M : PhysicalPnp.Machine) (x w : Word) (t : ℕ) (c : M.Config) :
    Native.unroll (silent M) t (lift M x w c) = .leaf (Native.outcome (M.run c t).control) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases c with ⟨pos,ctrl,tape⟩
    cases ctrl with
    | halt b =>
      have fixed := M.halt_persists (⟨pos,.halt b,tape⟩ : M.Config) (t:=0) (u:=t+1) (by omega) rfl
      rw [fixed]
      rfl
    | live q =>
      change Native.unroll (silent M) t (lift M x w (M.step ⟨pos,.live q,tape⟩)) = _
      rw [ih, first_step]

theorem no_reads (M : PhysicalPnp.Machine) (x w : Word) (t : ℕ) :
    Native.tree (silent M) t x w = .leaf (Native.outcome (M.run (M.initial x w) t).control) :=
  silent_run M x w t (M.initial x w)

open private run_halted from PhysicalPnp.OraclePhysicalMachine

private theorem same_control (M : PhysicalPnp.Machine) (a : Memory) (x w : Word) (t : ℕ) (c : M.Config) :
    (Native.run (silent M) a t (lift M x w c)).control = (M.run c t).control := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rcases c with ⟨pos,ctrl,tape⟩
    cases ctrl with
    | halt b =>
      rw [run_halted _ _ _ _ (b:=b) rfl,M.halt_persists _ (t:=0) (u:=t+1) (by omega) rfl]
      rfl
    | live q =>
      change (Native.run (silent M) a t (lift M x w (M.step ⟨pos,.live q,tape⟩))).control = _
      rw [ih,first_step]

/-- This identifies an actual halt, including a rejecting halt, at any time. -/
theorem silent_control (M : PhysicalPnp.Machine) (a : Memory) (x w : Word) (t : ℕ) :
    (Native.run (silent M) a t (Native.initial (silent M) x w)).control =
      (M.run (M.initial x w) t).control := same_control M a x w t (M.initial x w)

theorem ordinary_p (a : Memory) {L : Language} (p : PhysicalPnp.InP L) : Native.InP a L := by
  obtain ⟨M,clock,decides⟩ := p
  refine ⟨silent M,clock, fun x => ?_⟩
  rw [no_reads, decides]
  rfl

theorem ordinary_np (a : Memory) {L : Language} (np : PhysicalPnp.InNP L) : Native.InNP a L := by
  obtain ⟨M,size,time,_,correct⟩ := np
  refine ⟨silent M,size,time, fun x => (correct x).trans ?_⟩
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [no_reads]
  cases h : (M.run (M.initial x w) (time.eval x.length)).control with
  | live q => simp [Native.outcome,UniqueProbeTranscript.Tree.run]
  | halt b => cases b <;> simp [Native.outcome,UniqueProbeTranscript.Tree.run]

theorem ordinary_transfer {a : Memory} (complete : Represents a) (implementation : PhysicalPnp.InP a) :
    PEqualsNP := by
  intro L
  refine ⟨PhysicalPnp.p_subset_np, fun verified => ?_⟩
  obtain ⟨f,writes,rfl⟩ := complete L (ordinary_np a verified)
  exact MachineReduction.pullback f writes implementation

theorem positive_target (B : ℕ) (base : Memory) :
    ∃ a : Memory, (∀ w : Word, w.length ≤ B → a w = base w) ∧ EqualClasses a ∧
      (∀ L : Language, PhysicalPnp.InNP L → ∃ f, MachineReduction.Writes f ∧ a ∘ f = L) ∧
      (PhysicalPnp.InP a → PEqualsNP) := by
  obtain ⟨a,fixed,complete⟩ := represents_extending B base
  exact ⟨a,fixed,equal_of_represents complete, fun L np => complete L (ordinary_np a np),
    ordinary_transfer complete⟩

end PhysicalPnp.PaddedOracle
