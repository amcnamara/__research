import PhysicalPnp.WitnessPreparation
import PhysicalPnp.VerifierProjectionLineFiber
import PhysicalPnp.FixedSearchMaskReadout

/-! Worst-case inversion of the exposed verification bit. An ordinary writer
can return any compatible preimage, and may produce arbitrary garbage on
unreachable observations. The public file is available to both machines. -/
namespace PhysicalPnp.ProjectedWitnessInverse

open MachineReduction (Writes)
open BinarySATVerifier (accepts)
open VerifierProjectionLine (read)

/-- The exact verifier runs in polynomial time even if the writer returns a
long, ill-formed candidate on an unreachable observation. -/
theorem check_written {f : Word → Word} (written : Writes f) : InP (fun x=>accepts x (f x)) := by
  obtain ⟨p,size⟩ := WitnessPreparation.length_bound written
  let clock := 4*BinarySATMembership.instructionBound*(Polynomial.X+p+2)
  apply HistoryBoundaryNative.paired_pullback f (WitnessPreparation.prepares_of_writes written)
    BinarySATMembership.verifier clock
  intro x
  obtain ⟨t,cheap,ok⟩ := BinarySATVerifier.abstract_run x (f x)
  have run := BinarySATWindows.runs BinarySATProgram.program x (f x) ok
  apply BinarySATMembership.verifier.halt_persists _ _ run
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,
    BinarySATMembership.instructionBound_eval]
  calc
    2*(2*t)*(x.length+(f x).length+2) ≤ 2*(2*BinarySATVerifier.ticks x.length)*(x.length+p.eval x.length+2) := by
      gcongr; exact size x
    _ = _ := by ring

/-- The private state is returned as an ordinary binary word. Its length and
physical reading must match a target only when some admissible preimage exists. -/
def Selects (b : Bool) (f : Word → Word) : Prop :=
  ∀x : Word, (∃w : Word,w.length=x.length ∧ read x w=b) → (f x).length=x.length ∧ read x (f x)=b

/-- On a yes file any compatible mask suffices. On a no file even a writer
that produces an arbitrary output fails the ordinary verification check. -/
theorem accepting_iff : (∃f : Word → Word,Writes f ∧ Selects true f) ↔ PEqualsNP := by
  constructor
  · rintro ⟨f,written,selects⟩
    apply HistoryWriter.Reduction.raw_sat_iff.mp
    have answer : (fun x=>accepts x (f x))=HistoryCNF.binarySATLanguage := by
      funext x
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro yes
        have len := ((BinarySATMembership.accepts_iff x (f x)).mp yes).1
        exact (VerifierProjectionLine.fiber_iff x).mp ⟨_,len,(VerifierProjectionLine.read_eq x _ len.le).trans yes⟩
      · intro yes
        obtain ⟨len,ok⟩ := selects x ((VerifierProjectionLine.fiber_iff x).mpr yes)
        exact (VerifierProjectionLine.read_eq x _ len.le).symm.trans ok
    exact answer ▸ check_written written
  · intro equal
    refine ⟨FixedSearchNative.mask,FixedSearchNative.writes_of_equal equal,fun x possible=>?_⟩
    have len := FixedSearchNative.mask_length x
    exact ⟨len,(VerifierProjectionLine.read_eq x _ len.le).trans
      ((FixedSearchNative.mask_checked x).trans ((VerifierProjectionLine.fiber_iff x).mp possible))⟩

/-- The physical forward computation exposes a file and one bit. Every reachable
reading can be inverted with one fixed native routine per bit exactly when P=NP. -/
theorem both_iff : (∃f : Bool → Word → Word,∀b, Writes (f b) ∧ Selects b (f b)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨f,ok⟩; exact accepting_iff.mp ⟨f true,ok true⟩
  · intro equal
    obtain ⟨f,writer,acceptsAll⟩ := accepting_iff.mpr equal
    refine ⟨fun b=>if b then f else fun x=>List.replicate x.length true,?_⟩
    intro b
    cases b with
    | true => exact ⟨writer,acceptsAll⟩
    | false =>
      refine ⟨?_,fun x _=>⟨List.length_replicate,VerifierProjectionLine.all_ones_false x⟩⟩
      simpa using HistoryWriter.Padding.unary Polynomial.X true

end PhysicalPnp.ProjectedWitnessInverse
