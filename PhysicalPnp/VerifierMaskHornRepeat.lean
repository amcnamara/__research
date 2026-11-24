import PhysicalPnp.TotalWitnessBitPins
import PhysicalPnp.HistoryWriterStreamCompose

/-! An ordinary single-head writer outputs a fixed packet once per input bit,
then copies the input verbatim. The packet is in the finite instruction table.
The output track is fresh, delimited, and available from the origin. -/
namespace PhysicalPnp.VerifierMaskHornRepeat

open HistoryWriter.Stream
open private Copy prefixProgram location copy from PhysicalPnp.TotalWitnessBitPins
open private delimiter from PhysicalPnp.MachineReduction

/-- The input is also retained as the suffix when it is empty or malformed. -/
def pump (packet x : Word) : Word := (List.replicate x.length packet).flatten ++ x

private inductive Stage (width : ℕ) | test | emit (i : Fin width) deriving Fintype

private def jump (w : Word) (i : ℕ) : Option (Stage w.length) :=
  if h : i<w.length then some (.emit ⟨i,h⟩) else some .test

private def stage (w : Word) : Graph Unit (Stage w.length)
  | .test => .point () (fun v=>match v.raw with | .bit _=>.bump (jump w 0) | _=>.reset none)
  | .emit i => .emit (w.get i) (jump w (i.val+1))

/-- One pass through the fixed packet, entered at the first unprinted bit. -/
private theorem burst (w x : Word) (r : ℕ) (out pre rest : Word) (split : w=pre++rest) :
    Path (stage w) x (jump w pre.length) (location r out) rest.length
      (some .test) (location r (out++rest)) := by
  induction rest generalizing out pre with
  | nil =>
    have end_ : w=pre := by simpa using split
    rw [end_]
    simpa [jump] using Path.nil (G:=stage pre) (x:=x) (some .test) (location r out)
  | cons b bs ih =>
    have inside : pre.length<w.length := by rw [split]; simp
    have entry : w[pre.length]=b := by simp [split]
    have after := ih (out++[b]) (pre++[b]) (by simpa using split)
    rw [jump,dif_pos inside]
    apply Path.step
    simpa only [stage,next,push,location,List.get_eq_getElem,entry,List.length_append,
      List.length_singleton,List.append_assoc,List.singleton_append] using after

/-- Scanning the last input delimiter resets the input cursor for the copy. -/
private theorem prefix_run (w done rest out : Word) :
    Path (stage w) (done++rest) (some .test) (location done.length out)
      ((w.length+1)*rest.length+1) none (location 0 (out++(List.replicate rest.length w).flatten)) := by
  induction rest generalizing done out with
  | nil =>
    have step : next done (location done.length out) (stage w .test)=(none,location 0 out) := by
      simp [stage,next,view,location,delimiter,HistoryWriter.Stream.set,Function.update]
      funext u
      cases u
      simp
    simpa only [List.length_nil,List.append_nil,Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.flatten_nil] using
      (Path.step (G:=stage w) (x:=done) (q:=.test) (b:=location done.length out) (u:=0)
        (by rw [step]; exact Path.nil none (location 0 out)))
  | cons b bs ih =>
    have here : layout (done++b::bs) [] (done.length:ℤ)=.bit b := by
      simp [layout,List.getElem?_append_right (show (done.map Mark.bit).length≤done.length by simp),List.append_assoc]
    have read : next (done++b::bs) (location done.length out) (stage w .test) =
        (jump w 0,location (done.length+1) out) := by
      simp [stage,next,view,here,location,HistoryWriter.Stream.set,Function.update]
      funext u
      cases u
      simp
    have word := burst w (done++b::bs) (done.length+1) out [] w rfl
    have tail := ih (done++[b]) (out++w)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at tail
    rw [show (w.length+1)*(b::bs).length+1=(w.length+((w.length+1)*bs.length+1))+1 by
      rw [List.length_cons,Nat.mul_succ]; omega]
    apply Path.step
    rw [read]
    simpa only [List.length_cons,List.replicate_succ,List.flatten_cons,List.append_assoc] using word.append tail

private def graph (w : Word) := Compose.seq (stage w) (prefixProgram false) (some .read)

private theorem whole_run (w x : Word) :
    Path (graph w) x (some (.inl .test)) (zero Unit) ((w.length+3)*x.length+2)
      none (location x.length (pump w x)) := by
  have pre := prefix_run w [] x []
  have tail := copy (b:=false) [] x (List.replicate x.length w).flatten
  have both := Compose.seq_paths pre tail
  have ticks : (w.length+1)*x.length+1+(2*x.length+1)=(w.length+3)*x.length+2 := by ring
  simpa only [List.nil_append,List.length_nil,Compose.toSecond,Option.map_some,Option.map_none,graph,
    ticks,pump,location,zero] using both

/-- Concrete numeric clock after compiling cursor actions to ordinary head transitions. -/
def ticks (width length : ℕ) :=
  let t := (width+3)*length+2
  1+(t+1)*(2*t+2)

noncomputable def machine (w : Word) := compiler (graph w) (some (.inl .test))
noncomputable def output (w : Word) : Symbol (machine w).workSymbols→Mark := display (graph w) (some (.inl .test))

theorem native (w x : Word) : ∃u≤ticks w.length x.length,
    let M:=machine w
    let c:=M.run (M.initial x []) u
    c.control=.halt true ∧ MachineReduction.Fresh M (output w) (pump w x) c :=
  halts _ _ _ _ _ (whole_run w x)

theorem writes_pump (w : Word) : MachineReduction.Writes (pump w) := by
  apply HistoryWriter.Stream.writes (graph w) (some (.inl .test)) _
    (Polynomial.C (w.length+3)*Polynomial.X+2)
  intro x
  exact ⟨_,by simp,_,whole_run w x,rfl⟩

theorem pump_length (w x : Word) : (pump w x).length=(w.length+1)*x.length := by
  simp [pump,List.length_flatten,Nat.add_mul,Nat.mul_comm]
  ring

end PhysicalPnp.VerifierMaskHornRepeat
