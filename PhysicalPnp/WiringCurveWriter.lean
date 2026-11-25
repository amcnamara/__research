import PhysicalPnp.WiringCurveScan
import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.HistoryWriterLoader

/-! Fresh ordinary tape output for one field element in three bits,
least-significant first. The base field and constant coefficient 1 are
public; the variable curve coefficient is the emitted value c². -/
namespace PhysicalPnp.WiringCurve.Writer

open HistoryWriter HistoryWriter.Stream
open private delimiter from PhysicalPnp.MachineReduction

private inductive Label | scan (s : Scan.Bank) | first (a b c : Bool) | second (b c : Bool) | third (c : Bool)
  deriving Fintype

def spell (c : Five.Scalar) : Word := [c.val.testBit 0,c.val.testBit 1,c.val.testBit 2]

theorem spell_injective : Function.Injective spell := by decide +kernel

private def graph (f : Five.Scalar→Five.Scalar) : Graph Unit Label
  | .scan s=>.point () (fun v=>match v.raw with
      | .bit b=>.bump (some (.scan (Scan.tick s b)))
      | _=>let k:=(f (Scan.finish s)).val
           .stay (some (.first (k.testBit 0) (k.testBit 1) (k.testBit 2))))
  | .first a b c=>.emit a (some (.second b c))
  | .second b c=>.emit b (some (.third c))
  | .third c=>.emit c none

private def bank (i : ℕ) (w : Word) : Bank Unit := ⟨fun _=>i,w⟩

private theorem advance (i : ℕ) (w : Word) : Stream.set (bank i w) () (i+1)=bank (i+1) w := by
  have h : Function.update (fun _ : Unit=>i) () (i+1)=fun _=>i+1:=by funext u;cases u;simp
  simp [Stream.set,bank,h]

private theorem sweep (f : Five.Scalar→Five.Scalar) (s : Scan.Bank) (before tail : Word) :
    Path (graph f) (before++tail) (some (.scan s)) (bank before.length []) (tail.length+4) none
      (bank (before.length+tail.length) (spell (f (Scan.finish (tail.foldl Scan.tick s))))) := by
  induction tail generalizing s before with
  | nil=>
    simp only [List.append_nil,List.length_nil,List.foldl_nil,Nat.zero_add,Nat.add_zero]
    have emit (a b c : Bool) : Path (graph f) before (some (.first a b c)) (bank before.length []) 3 none
        (bank before.length [a,b,c]) := .step (.step (.step (.nil _ _)))
    apply Path.step
    simpa [graph,next,view,bank,delimiter,spell] using
      emit ((f (Scan.finish s)).val.testBit 0) ((f (Scan.finish s)).val.testBit 1) ((f (Scan.finish s)).val.testBit 2)
  | cons b xs ih=>
    have site:layout (before++b::xs) [] (before.length:ℤ)=.bit b:=by
      have at_:=Loader.layout_at (before++b::xs) ⟨before.length,by simp⟩;simpa using at_
    have path:=ih (Scan.tick s b) (before++[b])
    have file:(before++[b])++xs=before++b::xs:=by simp
    rw [file] at path
    apply Path.step
    simpa [graph,next,view,site,bank,advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path

/-- The parameter `f` describes a fixed field postprocessing, e.g. the
identity for the count residue or squaring for the Weierstrass coefficient. -/
theorem writes (f : Five.Scalar→Five.Scalar) : MachineReduction.Writes (fun x=>spell (f (Scan.coefficient x))) := by
  apply Stream.writes (graph f) (some (.scan Scan.initial)) _ (Polynomial.X+4)
  intro x
  refine ⟨x.length+4,by simp,bank x.length (spell (f (Scan.coefficient x))),?_,rfl⟩
  simpa [Scan.coefficient,bank,zero] using sweep f Scan.initial [] x

end PhysicalPnp.WiringCurve.Writer
