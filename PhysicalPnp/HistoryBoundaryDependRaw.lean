import PhysicalPnp.HistoryBoundaryDependTyped
import PhysicalPnp.BinarySATTape
import PhysicalPnp.HistoryWriterReduction

/-! Apply the dependency search to the repository's fixed raw-SAT verifier.
Every accepted selection mask has exactly the public input length. The
executable uses structural tape symbols and controls without enumerating
all possible control states to number them. -/
open private table from PhysicalPnp.BinarySATTape

private abbrev verifierTable := table

namespace PhysicalPnp.HistoryBoundaryDepend.Raw

open private Mode from PhysicalPnp.BinarySATCursors
open HistoryBoundaryDegree (result)

local instance : DecidableEq BinarySATProgram.Mode := fun x y => by
  cases x <;> cases y <;> simp <;> infer_instance

private def cursorEq {R Q : Type} [Fintype R] [DecidableEq R] [DecidableEq Q] : DecidableEq (Mode R Q) := fun x y => by
  cases x <;> cases y <;> simp <;> infer_instance

def source : LocalDevice := Typed.device verifierTable

private abbrev Stage :=
  Option (BinarySATProgram.Mode ⊕ BinarySATProgram.Mode × BinarySATWindows.Change BinarySATProgram.Reg)

private abbrev Work := Option (Mark × ((BinarySATProgram.Reg × Bool) → Bool))
private abbrev ControlState := Bool × Mode (BinarySATProgram.Reg × Bool) Stage

instance stateEq : DecidableEq source.State := by
  let cursor : DecidableEq (Mode (BinarySATProgram.Reg × Bool) Stage) := cursorEq
  let q : DecidableEq ControlState := @instDecidableEqProd _ _ inferInstance cursor
  let head := @Option.instDecidableEq _ (@Sum.instDecidableEq _ Bool q inferInstance)
  exact @instDecidableEqProd _ Bool (@instDecidableEqProd Work _ inferInstance head) inferInstance

def horizon (n : ℕ) := 2*(4*BinarySATVerifier.ticks n*(2*n+2))+1

/-- Accepting masks have a known exact length in this file format, so shorter
certificates are never searched. The first range row still safely allows blank
as a possible source state, leaving the dependency estimate conservative. -/
def run (x : Word) : Report :=
  @Typed.execute source.State stateEq (Typed.load verifierTable) (Typed.tick verifierTable) Prod.snd x x.length (horizon x.length) true

theorem response (x z : Word) (short : z.length≤x.length) :
    result source x z (horizon x.length)=BinarySATVerifier.accepts x z := by
  have typed : result source x z (horizon x.length)=
      result BinarySATMembership.verifier.device x z (horizon x.length) :=
    Typed.trajectory_view verifierTable (Fintype.equivFin _) (Fintype.equivFin _) x z _
  rw [typed,result,Verification.machine_load_pair]
  have native := BinarySATMembership.verifier.origin_output x z _ _ (BinarySATMembership.verifies x z short)
  rw [BinarySATMembership.clock_eval] at native
  simpa only [horizon,two_mul] using native

theorem correct (x : Word) : (run x).witness.isSome=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  change (Typed.execute source.load source.tick source.read x x.length (horizon x.length) true).witness.isSome=true ↔ _
  rw [Typed.fixed_complete,BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨z,len,yes⟩
    rw [response x z len.le] at yes
    exact ⟨z,(BinarySATMembership.accepts_iff x z).mp yes⟩
  · rintro ⟨z,len,valid,consistent⟩
    exact ⟨z,len,(response x z len.le).trans ((BinarySATMembership.accepts_iff _ _).mpr ⟨len,valid,consistent⟩)⟩

theorem returned (x z : Word) (h : (run x).witness=some z) :
    z.length=x.length ∧ BinarySATGrammar.valid x z=true ∧ BinarySATGrammar.Consistent (BinarySATGrammar.selected x z) := by
  obtain ⟨len,yes⟩ := Typed.fixed_sound source x z x.length (horizon x.length) h
  rw [response x z len.le] at yes
  exact (BinarySATMembership.accepts_iff x z).mp yes

theorem relevant (x : Word) : (run x).relevant=(active source x x.length (horizon x.length)).card :=
  Typed.fixed_relevant source x x.length _

theorem visits (x : Word) : (run x).trajectories=
    (scan (fun z => (HistoryBoundaryDegree.trajectory source x z (horizon x.length)).1)
      (group (active source x x.length (horizon x.length)) x.length)).2 :=
  Typed.fixed_visits source x x.length _

theorem trial_bound (x : Word) : (run x).trajectories ≤ 2^(run x).relevant := by
  rw [relevant]
  exact Typed.fixed_count source x x.length _

theorem work (x : Word) :
    let d := horizon x.length
    let r := run x
    r.rangeCells=d^2 ∧ r.sensitivityCells≤d^2 ∧ r.ruleCalls=r.trajectories*d^2 :=
  Typed.fixed_work source x x.length _

theorem native_criterion : InP (fun x => (run x).witness.isSome) ↔ PEqualsNP := by
  rw [show (fun x => (run x).witness.isSome)=HistoryCNF.binarySATLanguage from funext correct]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.HistoryBoundaryDepend.Raw
