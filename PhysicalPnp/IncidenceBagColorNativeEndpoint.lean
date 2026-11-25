import PhysicalPnp.IncidenceBagColorNativeDigits
import PhysicalPnp.HistoryWriterStreamCompose
import PhysicalPnp.HistoryWriterLoader

/-! A closed ordinary-input transducer for a numerical graph endpoint.
A unary address, zero separator, and one public position per width bit cause
the actual fixed-width field to be written on a fresh output track. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Native.Endpoint
open HistoryWriter.Stream

/-- If the separator is absent, the remaining width is zero. -/
def parse : Word→ℕ×ℕ
  | []=>(0,0)
  | false::xs=>(0,xs.length)
  | true::xs=>let p:=parse xs; (p.1+1,p.2)

theorem size (x : Word) : (parse x).1+(parse x).2≤x.length := by
  induction x with
  | nil=>rfl
  | cons bit xs ih=>cases bit <;> simp [parse]; omega

def frame (address width : ℕ) : Word := List.replicate address true++false::List.replicate width false

theorem parse_frame (address width : ℕ) : parse (frame address width)=(address,width) := by
  induction address with
  | zero=>simp [frame,parse]
  | succ a ih=>
    change parse (List.replicate (a+1) true++_)=_
    rw [List.replicate_succ]
    change ((parse (frame a width)).1+1,(parse (frame a width)).2)=_
    rw [ih]

def output (x : Word) := Emit.digits (parse x).2 (parse x).1

inductive Load | head | addr | tail | width
  deriving Fintype,DecidableEq

def load : Graph Reg Load
  | .head=>.point .scan fun v=>match v.raw with
    | .bit true=>.bump (some .addr)
    | .bit false=>.bump (some .tail)
    | _=>.stay none
  | .addr=>.point .address fun _=>.bump (some .head)
  | .tail=>.point .scan fun v=>match v.raw with
    | .bit _=>.bump (some .width)
    | _=>.stay none
  | .width=>.point .width fun _=>.bump (some .tail)

private def args (a w pos : ℕ) : Bank Reg :=
  ⟨fun r=>match r with | .address=>a | .width=>w | .scan=>pos | _=>0,[]⟩

@[simp] private theorem argsAddress (a w i : ℕ) : (args a w i).reg .address=a := rfl
@[simp] private theorem argsWidth (a w i : ℕ) : (args a w i).reg .width=w := rfl
@[simp] private theorem argsScan (a w i : ℕ) : (args a w i).reg .scan=i := rfl

@[simp] private theorem putScan (a w i j : ℕ) :
    HistoryWriter.Stream.set (args a w i) .scan j=args a w j := by
  unfold HistoryWriter.Stream.set args; congr 1; funext r; cases r <;> simp [Function.update_apply]
@[simp] private theorem putAddress (a w i j : ℕ) :
    HistoryWriter.Stream.set (args a w i) .address j=args j w i := by
  unfold HistoryWriter.Stream.set args; congr 1; funext r; cases r <;> simp [Function.update_apply]
@[simp] private theorem putWidth (a w i j : ℕ) :
    HistoryWriter.Stream.set (args a w i) .width j=args a j i := by
  unfold HistoryWriter.Stream.set args; congr 1; funext r; cases r <;> simp [Function.update_apply]

open private layout_delimiter from PhysicalPnp.UnaryClock

private theorem atEnd (pre : Word) : layout pre [] (pre.length:ℤ)=.delimiter :=
  (layout_delimiter pre [] _).mpr rfl

private theorem atBit (pre rest : Word) (b : Bool) : layout (pre++b::rest) [] (pre.length:ℤ)=.bit b := by
  have h:=HistoryWriter.Loader.layout_at (pre++b::rest) ⟨pre.length,by simp⟩
  simpa [List.getElem_append_right] using h

private theorem one {x : Word} {b c : Bank Reg} {q : Load} {p : Option Load} (eq : next x b (load q)=(p,c)) :
    Path load x (some q) b 1 p c := by apply Path.step; rw [eq]; exact .nil ..

private theorem tail (pre rest : Word) (a w : ℕ) :
    Path load (pre++rest) (some .tail) (args a w pre.length) (2*rest.length+1) none
      (args a (w+rest.length) (pre.length+rest.length)) := by
  induction rest generalizing pre w with
  | nil=>
    simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact one (by simp [load,next,view,args,atEnd])
  | cons bit rest ih=>
    have first : next (pre++bit::rest) (args a w pre.length) (load .tail)=
        (some .width,args a w (pre.length+1)) := by
      simp [load,next,view,atBit]
    have second : next (pre++bit::rest) (args a w (pre.length+1)) (load .width)=
        (some .tail,args a (w+1) (pre.length+1)) := by simp [load,next]
    have after:=ih (pre++[bit]) (w+1)
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at after
    simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ((one first).append (one second)).append after

private theorem head (pre rest : Word) (a : ℕ) :
    ∃t≤2*rest.length+1,Path load (pre++rest) (some .head) (args a 0 pre.length) t none
      (args (a+(parse rest).1) (parse rest).2 (pre.length+rest.length)) := by
  induction rest generalizing pre a with
  | nil=>
    simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,parse]
    exact ⟨1,le_refl _,one (by simp [load,next,view,args,atEnd])⟩
  | cons bit rest ih=>
    cases bit with
    | false=>
      have first : next (pre++false::rest) (args a 0 pre.length) (load .head)=
          (some .tail,args a 0 (pre.length+1)) := by simp [load,next,view,atBit]
      have after:=tail (pre++[false]) rest a 0
      simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,Nat.zero_add] at after
      refine ⟨1+(2*rest.length+1),by simp; omega,?_⟩
      simpa [parse,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (one first).append after
    | true=>
      have first : next (pre++true::rest) (args a 0 pre.length) (load .head)=
          (some .addr,args a 0 (pre.length+1)) := by simp [load,next,view,atBit]
      have second : next (pre++true::rest) (args a 0 (pre.length+1)) (load .addr)=
          (some .head,args (a+1) 0 (pre.length+1)) := by simp [load,next]
      obtain ⟨u,hu,after⟩:=ih (pre++[true]) (a+1)
      simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at after
      refine ⟨1+1+u,by simp; omega,?_⟩
      simpa [parse,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ((one first).append (one second)).append after

def program : Graph Reg (Load⊕State) := Compose.seq load graph (some .start)
def start : Option (Load⊕State) := some (.inl .head)

theorem path (x : Word) : ∃t≤7*x.length+3,∃b,Path program x start (zero Reg) t none b ∧ b.out=output x := by
  obtain ⟨s,hs,setup⟩:=head [] x 0
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at setup
  have zero_ : args 0 0 0=zero Reg := by unfold args zero; congr 1; funext r; cases r <;> rfl
  rw [zero_] at setup
  obtain ⟨u,hu,b,run,out,_,_⟩:=endpoint x (args (parse x).1 (parse x).2 x.length)
  have cap:=size x
  change u≤4*(parse x).1+5*(parse x).2+2 at hu
  exact ⟨s+u,by omega,b,Compose.seq_paths setup run,by simpa [args,output] using out⟩

/-- A single length-independent native transducer starts on the original
ordinary tape and halts at the origin with fresh delimited output. -/
theorem native (x : Word) :
    ∃t≤1+(7*x.length+4)*(2*(7*x.length+3)+2),
      let M:=compiler program start
      let c:=M.run (M.initial x []) t
      c.control=.halt true ∧ MachineReduction.Fresh M (display program start) (output x) c := by
  obtain ⟨s,hs,b,p,out⟩:=path x
  obtain ⟨t,ht,ran,fresh⟩:=halts program start x b s p
  refine ⟨t,ht.trans ?_,ran,out ▸ fresh⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _

theorem writes : MachineReduction.Writes output := by
  apply HistoryWriter.Stream.writes program start output (7*Polynomial.X+3)
  intro x
  simpa using path x

/-- Every endpoint in the actual graph has this exact field and fits the
spelling. The frame is charged as a real unary input to the native writer. -/
theorem graph_field (x : Word) (v : Fin (raw x).sites) :
    output (frame v.val (raw x).sites.size)=Emit.digits (Emit.run x).next.size v.val ∧
    (output (frame v.val (raw x).sites.size)).foldr Nat.bit 0=v.val := by
  simp only [output,parse_frame,(Emit.run_exact x).1]
  exact ⟨trivial,Emit.digits_value _ _ (v.isLt.trans (Nat.lt_size_self _))⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Native.Endpoint
