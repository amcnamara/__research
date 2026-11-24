import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.HistoryWriterComposition
import PhysicalPnp.BinarySATRaw

/-! A fixed-sign unit on the original numeric name zero can be inserted by an
ordinary bounded tape writer, including on noncanonical binary name spellings. -/

namespace PhysicalPnp.TotalWitnessBit

open HistoryWriter.Stream
open private frame from PhysicalPnp.HistoryCNF
open private delimiter from PhysicalPnp.MachineReduction

private inductive Copy | head | read | emit (b : Bool) deriving Fintype

private def prefixProgram (b : Bool) : Graph Unit Copy
  | .head => .emit b (some .read)
  | .read => .point () fun v => match v.raw with
    | .bit t => .bump (some (.emit t))
    | _ => .stay none
  | .emit t => .emit t (some .read)

private def location (r : ℕ) (out : Word) : Bank Unit := ⟨fun _ => r,out⟩

private theorem copy {b : Bool} (done rest out : Word) :
    Path (prefixProgram b) (done++rest) (some .read) (location done.length out) (2*rest.length+1)
      none (location (done++rest).length (out++rest)) := by
  induction rest generalizing done out with
  | nil =>
    simpa only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add] using
      (Path.step (G:=prefixProgram b) (x:=done) (b:=location done.length out) (q:=.read) (u:=0)
        (by simpa [prefixProgram,next,view,location,delimiter] using
          (Path.nil (G:=prefixProgram b) (x:=done) none (location done.length out))))
  | cons t rest ih =>
    have atBit : layout (done++t::rest) [] (done.length:ℤ)=.bit t := by
      simp [layout,List.getElem?_append_right (show (done.map Mark.bit).length≤done.length by simp),
        List.append_assoc]
    have stepOne : next (done++t::rest) (location done.length out) (prefixProgram b .read) =
        (some (.emit t),location (done.length+1) out) := by
      simp [prefixProgram,next,view,atBit,location,HistoryWriter.Stream.set,Function.update]
      funext u
      cases u
      simp
    have after := ih (done++[t]) (out++[t])
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at after
    rw [show 2*(t::rest).length+1=(2*rest.length+1+1)+1 by simp; omega]
    apply Path.step
    rw [stepOne]
    apply Path.step
    simpa only [List.length_append] using after

theorem writes_cons (b : Bool) : MachineReduction.Writes (fun x : Word => b::x) := by
  apply HistoryWriter.Stream.writes (prefixProgram b) (some .head) _ (2*Polynomial.X+2)
  intro x
  refine ⟨2*x.length+1+1,by simp,location x.length (b::x),?_,rfl⟩
  apply Path.step
  simpa [location] using copy (b:=b) [] x [b]

theorem writes_prepend (bs : Word) : MachineReduction.Writes (fun x : Word => bs++x) := by
  induction bs with
  | nil =>
    simpa only [List.nil_append] using
      (HistoryWriter.Stream.writes (prefixProgram false) (some .read) (fun x=>x)
        (2*Polynomial.X+1) (fun x=>⟨2*x.length+1,by simp,location x.length x,
          by simpa [location,zero] using copy (b:=false) [] x [],rfl⟩))
  | cons b bs ih =>
    exact HistoryWriter.writes_comp (f:=fun x:Word=>bs++x) (g:=fun x:Word=>b::x) ih (writes_cons b)

/-- A complete framed unit row, without consuming or reserializing the following file. -/
def pin (b : Bool) (y : Word) : Word := [true,true,b,false,false]++y

theorem writes_pin (b : Bool) : MachineReduction.Writes (pin b) := writes_prepend _

theorem parse_pin {y : Word} {F : Std.Sat.CNF ℕ} (parsed : HistoryCNF.parse y=some F) (b : Bool) :
    HistoryCNF.parse (pin b y)=some ([(0,b)]::F) := by
  obtain ⟨rows,rfl,rfl⟩ := (BinarySATRaw.parse_iff ..).mp parsed
  exact BinarySATRaw.parse_code ([(([] : Word),b)]::rows)

theorem pin_iff {y : Word} {F : Std.Sat.CNF ℕ} (parsed : HistoryCNF.parse y=some F) (b : Bool) :
    HistoryCNF.BinarySAT (pin b y) ↔ ∃ a : ℕ→Bool, F.eval a=true ∧ a 0=b := by
  simp [HistoryCNF.BinarySAT,parse_pin parsed b,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval,
    and_comm]

/-- The image is satisfiable on *every* input and all of its models agree on the tag. -/
def Forces (L : Language) (f : Word→Word) : Prop := ∀ x, ∃ F : Std.Sat.CNF ℕ,
  HistoryCNF.parse (f x)=some F ∧ (∃ a,F.eval a=true) ∧ ∀ a,F.eval a=true → a 0=L x

theorem signed_test {L : Language} {f : Word→Word} (forced : Forces L f) (x : Word) (b : Bool) :
    HistoryCNF.BinarySAT (pin b (f x)) ↔ L x=b := by
  obtain ⟨F,parse,⟨w,model⟩,all⟩:=forced x
  rw [pin_iff parse]
  exact ⟨fun ⟨a,ok,bit⟩=>(all a ok).symm.trans bit,fun hit=>⟨w,model,(all w model).trans hit⟩⟩

end PhysicalPnp.TotalWitnessBit
