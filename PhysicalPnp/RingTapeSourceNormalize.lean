import PhysicalPnp.RingTapeSource
import PhysicalPnp.HistoryWriterStreamPins

/-! A fixed single-head transducer validates the complete input before writing a fresh
output. It rereads a valid file verbatim. Otherwise it emits the same eleven bits for
every rejected spelling. -/
namespace PhysicalPnp.RingTapeSource

open HistoryWriter Stream
open BinarySATGrammar (State)
open private bank set_row single delim from PhysicalPnp.HistoryWriterStreamGrid
open private raw from PhysicalPnp.HistoryWriterStreamPins

inductive Label
  | scan (q : State) | copy | emitCopy (b : Bool) | fixed (i : Fin 11)
  deriving DecidableEq, Fintype

def program : Graph Bool Label
  | .scan q => .point false fun v=>match v.raw with
      | .bit b => .bump (some (.scan (advance q b)))
      | _ => .reset (if q=.done then some .copy else some (.fixed 0))
  | .copy => .point false fun v=>match v.raw with
      | .bit b => .bump (some (.emitCopy b))
      | _ => .stay none
  | .emitCopy b => .emit b (some .copy)
  | .fixed i => .emit (badFile.get i)
      (if h : i.val+1<11 then some (.fixed ⟨i.val+1,h⟩) else none)

private theorem at_bit (front rest : Word) (b : Bool) :
    layout (front++b::rest) [] front.length=.bit b := by
  rw [raw _ _ (by simp)]
  simp [HistoryWriter.Stream.Pins.data]

private theorem scan_prefix (q : State) (xs front rest : Word) :
    Path program (front++xs++rest) (some (.scan q)) (bank front.length 0 []) xs.length
      (some (.scan (xs.foldl advance q))) (bank (front.length+xs.length) 0 []) := by
  induction xs generalizing q front with
  | nil => simp; exact .nil _ _
  | cons b xs ih =>
    rw [List.length_cons]
    apply Path.step
    have one : next (front++b::xs++rest) (bank front.length 0 []) (program (.scan q))=
        (some (.scan (advance q b)),bank (front.length+1) 0 []) := by
      simp [program,next,view,at_bit]
    rw [one]
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 xs.length]
      using ih (advance q b) (front++[b])

private theorem copy_run (front xs : Word) :
    Path program (front++xs) (some .copy) (bank front.length 0 front) (2*xs.length+1)
      none (bank (front++xs).length 0 (front++xs)) := by
  induction xs generalizing front with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add]
    apply single
    simp [program,next,view,(delim front front.length).mpr rfl]
  | cons b xs ih =>
    have move : next (front++b::xs) (bank front.length 0 front) (program .copy)=
        (some (.emitCopy b),bank (front.length+1) 0 front) := by
      simp [program,next,view,at_bit]
    rw [List.length_cons,show 2*(xs.length+1)+1=(2*xs.length+1)+1+1 by omega]
    apply Path.step
    rw [move]
    apply Path.step
    change Path program _ (some .copy) (bank (front.length+1) 0 (front++[b])) _ _ _
    simpa [List.append_assoc] using ih (front++[b])

private theorem fixed_run (x : Word) :
    Path program x (some (.fixed 0)) (bank 0 0 []) 11 none (bank 0 0 badFile) := by
  iterate 11 apply Path.step
  exact .nil _ _

private theorem zero_eq : bank 0 0 []=zero Bool := by
  unfold bank zero
  congr 1
  funext b
  cases b <;> rfl

theorem executes (x : Word) :
    ∃t≤3*x.length+12, ∃b,Path program x (some (.scan .top)) (zero Bool) t none b ∧ b.out=normalize x := by
  have first : Path program x (some (.scan .top)) (zero Bool) x.length
      (some (.scan (x.foldl advance .top))) (bank x.length 0 []) := by
    simpa [zero_eq] using scan_prefix .top x [] []
  have ending := (delim x x.length).mpr rfl
  by_cases good : x.foldl advance .top=.done
  · have changePass : Path program x (some (.scan (x.foldl advance .top))) (bank x.length 0 [])
        1 (some .copy) (bank 0 0 []) := by
      apply single
      simp [program,next,view,ending,good]
    have last : Path program x (some .copy) (bank 0 0 []) (2*x.length+1)
        none (bank x.length 0 x) := by simpa using copy_run [] x
    exact ⟨_,by omega,_,(first.append changePass).append last,by simp [normalize,wellformed,good,bank]⟩
  · have changePass : Path program x (some (.scan (x.foldl advance .top))) (bank x.length 0 [])
        1 (some (.fixed 0)) (bank 0 0 []) := by
      apply single
      simp [program,next,view,ending,good]
    exact ⟨_,by omega,_,(first.append changePass).append (fixed_run x),
      by simp [normalize,wellformed,good,bank]⟩

/-- Native compiler clock is 1+(p+1)(2p+2) with p(L)=3L+12. -/
theorem normalize_writes : MachineReduction.Writes normalize := by
  apply Stream.writes program (some (.scan .top)) normalize (3*Polynomial.X+12)
  simpa using executes

end PhysicalPnp.RingTapeSource
