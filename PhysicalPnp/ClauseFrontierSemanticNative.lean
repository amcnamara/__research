import PhysicalPnp.ClauseFrontierSemanticCodec
import PhysicalPnp.HistoryWriterStreamCompiler

/-! A fixed ordinary single-head reduction. Its first input pass validates
the three nested frames. Its second pass writes the public sibling gadget. -/
namespace PhysicalPnp.ClauseFrontierSemantic.Native

open HistoryWriter.Stream
open private delimiter from PhysicalPnp.MachineReduction

private inductive Batch | header | reject | event (q : Phase) (b : Bool) deriving Fintype
private def bytes : Batch→Word
  | .header => header
  | .reject => output [[]]
  | .event q b => packet q b

private theorem short (t : Batch) : (bytes t).length≤18 := by
  cases t with
  | event q b=>cases q <;> cases b <;> decide
  | _=>decide

private inductive Mode
  | check (q : Phase) | read (q : Phase) | emit (t : Batch) (i : Fin 18)
  deriving Fintype

private def resume : Batch→Option Mode
  | .header=>some (.read .top)
  | .reject=>none
  | .event q b=>some (.read (ClauseFrontierSemantic.next q b))

private def jump (t : Batch) (k : ℕ) : Option Mode :=
  if h : k<(bytes t).length then some (.emit t ⟨k,lt_of_lt_of_le h (short t)⟩) else resume t

private def chosen (q : Phase) : Batch := if q=.done then .header else .reject

private def driver : Graph Unit Mode
  | .check q => .point () fun v=>match v.raw with
    | .bit b=>.bump (some (.check (ClauseFrontierSemantic.next q b)))
    | _=>.reset (jump (chosen q) 0)
  | .read q => .point () fun v=>match v.raw with
    | .bit b=>.bump (jump (.event q b) 0)
    | _=>.stay none
  | .emit t j=>.emit ((bytes t).getD j false) (jump t (j.val+1))

private def pos (r : ℕ) (o : Word) : Bank Unit := ⟨fun _=>r,o⟩

private theorem here (done rest : Word) (v : Bool) :
    layout (done++v::rest) [] (done.length:ℤ)=.bit v := by
  simp [layout,List.getElem?_append_right (show (done.map Mark.bit).length≤done.length by simp),
    List.append_assoc]

private theorem emit (t : Batch) (x : Word) (r : ℕ) (o pre rest : Word) (eq : bytes t=pre++rest) :
    Path driver x (jump t pre.length) (pos r o) rest.length (resume t) (pos r (o++rest)) := by
  induction rest generalizing o pre with
  | nil =>
    have end_ : bytes t=pre := by simpa using eq
    simp only [List.length_nil,List.append_nil,jump,end_,lt_self_iff_false,if_false]
    exact .nil _ _
  | cons b bs ih =>
    have hi : pre.length<(bytes t).length := by rw [eq]; simp
    have hb : (bytes t).getD pre.length false=b := by simp [List.getD,eq]
    have tail := ih (o++[b]) (pre++[b]) (by simpa using eq)
    rw [jump,dif_pos hi]
    apply Path.step
    simpa only [driver,HistoryWriter.Stream.next,push,pos,hb,List.length_append,List.length_singleton,
      List.append_assoc,List.singleton_append] using tail

private theorem validate (done rest o : Word) (q : Phase) :
    Path driver (done++rest) (some (.check q)) (pos done.length o) (rest.length+1)
      (jump (chosen (finish q rest)) 0) (pos 0 o) := by
  induction rest generalizing done q with
  | nil =>
    apply Path.step
    simpa only [driver,HistoryWriter.Stream.next,view,pos,delimiter,List.append_nil,finish]
      using (Path.nil (G:=driver) (x:=done) (jump (chosen q) 0) (pos 0 o))
  | cons b bs ih=>
    have step : HistoryWriter.Stream.next (done++b::bs) (pos done.length o) (driver (.check q))=
        (some (.check (ClauseFrontierSemantic.next q b)),pos (done.length+1) o) := by
      simp only [driver,HistoryWriter.Stream.next,view,here,pos,HistoryWriter.Stream.set]
      congr
    apply Path.step
    rw [step]
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,finish]
      using ih (done++[b]) (ClauseFrontierSemantic.next q b)

private theorem write (done rest o : Word) (q : Phase) :
    Path driver (done++rest) (some (.read q)) (pos done.length o)
      (rest.length+(stream q rest).length+1) none (pos (done++rest).length (o++stream q rest)) := by
  induction rest generalizing done o q with
  | nil=>
    apply Path.step
    simpa only [driver,HistoryWriter.Stream.next,view,pos,delimiter,List.append_nil,stream]
      using (Path.nil (G:=driver) (x:=done) none (pos done.length o))
  | cons b bs ih=>
    have first : HistoryWriter.Stream.next (done++b::bs) (pos done.length o) (driver (.read q))=
        (jump (.event q b) 0,pos (done.length+1) o) := by
      simp only [driver,HistoryWriter.Stream.next,view,here,pos,HistoryWriter.Stream.set]
      congr
    have burst:=emit (.event q b) (done++b::bs) (done.length+1) o [] (packet q b) rfl
    have tail:=ih (done++[b]) (o++packet q b) (ClauseFrontierSemantic.next q b)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at tail
    convert Path.step (G:=driver) (b:=pos done.length o) (q:=.read q) (x:=done++b::bs)
      (by rw [first]; exact burst.append tail) using 1
    · simp [stream]; omega
    · simp [stream,List.append_assoc]

private theorem run (x : Word) : ∃t≤6*x.length+22,∃b,
    Path driver x (some (.check .top)) (zero Unit) t none b ∧ b.out=reduce x := by
  have checked := validate [] x [] .top
  simp only [List.nil_append,List.length_nil] at checked
  change Path driver x (some (.check .top)) (zero Unit) _ _ _ at checked
  by_cases ok : finish .top x=.done
  · simp only [chosen,ok,if_true] at checked
    have head:=emit .header x 0 [] [] header rfl
    have tail:=write [] x header .top
    simp only [List.nil_append,List.length_nil] at head tail
    have run:=checked.append (head.append tail)
    refine ⟨_,?_,_,run,?_⟩
    · have := stream_bound .top x
      have : header.length=12 := by decide
      omega
    · simp [reduce,ok,pos]
  · simp only [chosen,ok,if_false] at checked
    have out:=emit .reject x 0 [] [] (output [[]]) rfl
    simp only [List.nil_append,List.length_nil] at out
    have size : (output [[]]).length=18 := by decide
    exact ⟨_,by omega,_,checked.append out,by simp [reduce,ok,pos]⟩

/-- Upper deadline on numerical single-head tape transitions. -/
def ticks (L : ℕ) := let u:=6*L+22; 1+(u+1)*(2*u+2)

noncomputable def machine := compiler driver (some (.check .top))
noncomputable def display : Symbol machine.workSymbols→Mark := HistoryWriter.Stream.display driver (some (.check .top))

theorem halts (x : Word) : ∃t≤ticks x.length,
    let c:=machine.run (machine.initial x []) t
    c.control=.halt true ∧ MachineReduction.Fresh machine display (reduce x) c := by
  obtain ⟨t,ht,b,path,eq⟩:=run x
  obtain ⟨u,hu,stop,wrote⟩:=HistoryWriter.Stream.halts _ _ _ _ _ path
  have time : 1+(t+1)*(2*t+2) ≤ ticks x.length := Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.add_le_add_right ht 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) 2)) 1
  exact ⟨u,hu.trans time,stop,eq ▸ wrote⟩

theorem writes_reduce : MachineReduction.Writes reduce := by
  apply HistoryWriter.Stream.writes driver (some (.check .top)) reduce (6*Polynomial.X+22)
  simpa using run

end PhysicalPnp.ClauseFrontierSemantic.Native
