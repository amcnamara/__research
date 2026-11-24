import PhysicalPnp.FixedSearchNativeOutput
import PhysicalPnp.OracleCertificateEnumerationProgram

/-! A fixed streaming instruction-fetch control. Its only unbounded registers
are unary row/column counters and the literal output payload. The table, the
addresses, and the payload widths are all input data. -/
namespace PhysicalPnp.FixedSearchNativeLookup

open OracleCertificateEnumeration (Reg row edits)
open OracleCertificateEnumeration.Parallel

inductive Phase where
  | rowArg | colArg | rows | cols | skipRow | skipField (inRow : Bool)
  | skipBit (inRow : Bool) | readField | readBit
  deriving Fintype, DecidableEq

inductive Delta | keep | rowUp | colUp | rowDown | colDown | emit (b : Bool)
  deriving DecidableEq
inductive Cmd | go (q : Phase) (edit : Delta) | stop (answer : Bool)
  deriving DecidableEq

def op (q : Phase) (hasRow hasCol b : Bool) : Cmd :=
  match q with
  | .rowArg => if b then .go .rowArg .rowUp else .go .colArg .keep
  | .colArg => if b then .go .colArg .colUp else .go .rows .keep
  | .rows => if !b then .stop false else if hasRow then .go .skipRow .rowDown else .go .cols .keep
  | .cols => if !b then .stop false else if hasCol then .go (.skipField false) .colDown else .go .readField .keep
  | .skipRow => if b then .go (.skipField true) .keep else .go .rows .keep
  | .skipField inRow => if b then .go (.skipBit inRow) .keep else .go (if inRow then .skipRow else .cols) .keep
  | .skipBit inRow => .go (.skipField inRow) .keep
  | .readField => if b then .go .readBit .keep else .stop true
  | .readBit => .go .readField (.emit b)

structure Cursor where
  phase : Phase
  rows : ℕ
  cols : ℕ
  saved : Word
  deriving DecidableEq

def advance (s : Cursor) (q : Phase) : Delta → Cursor
  | .keep => {s with phase:=q}
  | .rowUp => ⟨q,s.rows+1,s.cols,s.saved⟩
  | .colUp => ⟨q,s.rows,s.cols+1,s.saved⟩
  | .rowDown => ⟨q,s.rows-1,s.cols,s.saved⟩
  | .colDown => ⟨q,s.rows,s.cols-1,s.saved⟩
  | .emit b => ⟨q,s.rows,s.cols,b::s.saved⟩

@[simp] theorem advance_phase (s : Cursor) (q : Phase) (d : Delta) : (advance s q d).phase=q := by cases d <;> rfl

def feed : Word → Cursor → Bool × Word
  | [],s => (false,s.saved.reverse)
  | b::xs,s => match op s.phase (0<s.rows) (0<s.cols) b with
    | .stop v => (v,s.saved.reverse)
    | .go q d => feed xs (advance s q d)

def start : Cursor := ⟨.rowArg,0,0,[]⟩
def scan (data : Word) := feed data start

inductive Mode | load | scan (q : Phase)
  deriving Fintype, DecidableEq

private def delta : Delta → Reg → Edit Mark
  | .keep => edits (d:=pop)
  | .rowUp => edits (b:=push (.bit false)) (d:=pop)
  | .colUp => edits (d:=pop) (e:=push (.bit false))
  | .rowDown => edits (b:=pop) (d:=pop)
  | .colDown => edits (d:=pop) (e:=pop)
  | .emit b => edits (c:=push (.bit b)) (d:=pop)

/-- Actual finite top-of-stack instructions, independent of all program sizes. -/
def graph : Graph Reg Mark Mode
  | .load,o => match o .raw with
    | some a => (.inl .load,edits (a:=pop) (d:=push a))
    | none => (.inl (.scan .rowArg),edits)
  | .scan q,o => match o .temp with
    | some (.bit b) => match op q (o .unary).isSome (o .left).isSome b with
      | .stop v => (.inr v,edits (c:=push .delimiter) (d:=pop))
      | .go k d => (.inl (.scan k),delta d)
    | _ => (.inr false,edits (c:=push .delimiter))

private def word := List.map Mark.bit
private def marks (n : ℕ) := List.replicate n (Mark.bit false)

def bank (raw data : Word) (s : Cursor) : OracleCertificateEnumeration.Stack.Bank Reg Mark :=
  row (word raw) (marks s.rows) (word s.saved) (word data) (marks s.cols) []

private theorem marks_top (n : ℕ) : (marks n).head?.isSome=decide (0<n) := by
  cases n <;> simp [marks,List.replicate_succ]

private theorem go (s : Cursor) (b : Bool) (xs : Word) (q : Phase) (d : Delta)
    (step : op s.phase (0<s.rows) (0<s.cols) b = .go q d) :
    next graph (.scan s.phase) (bank [] (b::xs) s) = (.inl (.scan q),bank [] xs (advance s q d)) := by
  cases d <;> simp [next,graph,bank,word,marks_top,step,delta,edits,advance] <;> simp [marks,List.replicate_succ]

private theorem stop (s : Cursor) (b : Bool) (xs : Word) (v : Bool)
    (step : op s.phase (0<s.rows) (0<s.cols) b = .stop v) :
    ∃out,next graph (.scan s.phase) (bank [] (b::xs) s)=(.inr v,out) ∧
      out Reg.count=Mark.delimiter::word s.saved := by
  refine ⟨row [] (marks s.rows) (.delimiter::word s.saved) (word xs) (marks s.cols) [],?_,rfl⟩
  simp [next,graph,bank,word,marks_top,step,edits]

private theorem stream (xs : Word) (s : Cursor) :
    ∃out t,t≤xs.length+1 ∧ Path graph (.inl (.scan s.phase)) (bank [] xs s) t (.inr (feed xs s).1) out ∧
      out Reg.count=Mark.delimiter::word (feed xs s).2.reverse := by
  induction xs generalizing s with
  | nil =>
    have one : ∃out,next graph (.scan s.phase) (bank [] [] s)=(.inr false,out) ∧
        out Reg.count=Mark.delimiter::word s.saved := by
      refine ⟨row [] (marks s.rows) (.delimiter::word s.saved) [] (marks s.cols) [],?_,rfl⟩
      simp [next,graph,bank,word,edits]
    obtain ⟨out,tick,done⟩ := one
    refine ⟨out,1,by simp,?_,by simpa [feed] using done⟩
    apply Path.step
    rw [tick]
    exact .nil _ _
  | cons b xs ih =>
    cases cmd : op s.phase (0<s.rows) (0<s.cols) b with
    | stop v =>
      obtain ⟨out,tick,done⟩ := stop s b xs v cmd
      refine ⟨out,1,by simp,?_,by simpa [feed,cmd] using done⟩
      apply Path.step
      rw [tick]
      simpa [feed,cmd] using (Path.nil (G:=graph) (.inr v) out)
    | go q d =>
      obtain ⟨out,t,cheap,rest,done⟩ := ih (advance s q d)
      refine ⟨out,t+1,by simp; omega,?_,by simpa [feed,cmd] using done⟩
      apply Path.step
      rw [go s b xs q d cmd]
      simpa [feed,cmd] using rest

private theorem reverseInput (raw data : Word) : Path graph (.inl .load) (bank raw data start) (raw.length+1)
    (.inl (.scan .rowArg)) (bank [] (raw.reverse++data) start) := by
  induction raw generalizing data with
  | nil =>
    simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.zero_add]
    apply Path.step
    simpa [next,graph,bank,start,marks,word,edits] using (Path.nil (G:=graph) (.inl (.scan .rowArg)) (bank [] data start))
  | cons b raw ih =>
    apply Path.step
    simpa [next,graph,bank,start,marks,word,edits,List.append_assoc] using ih (b::data)

/-- Total on arbitrary binary strings, including truncation. The success bit
indicates that a complete selected entry was read. The output on failure is the
prefix of the selected payload received so far. -/
theorem control (data : Word) : ∃out t,t≤2*data.length+2 ∧
    Path graph (.inl .load) (OracleCertificateEnumeration.Stack.load Reg.raw Mark.bit data) t (.inr (scan data).1) out ∧
    (out Reg.count).reverse=(scan data).2.map Mark.bit ++ [.delimiter] := by
  obtain ⟨out,t,cheap,path,saved⟩ := stream data start
  have load := reverseInput data.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at load
  have ini : OracleCertificateEnumeration.Stack.load Reg.raw Mark.bit data=bank data.reverse [] start := by
    funext r; cases r <;> simp [OracleCertificateEnumeration.Stack.load,bank,start,word,marks,row]
  refine ⟨out,data.length+1+t,by omega,ini ▸ load.join path,?_⟩
  rw [saved]
  simp [word,scan]

end PhysicalPnp.FixedSearchNativeLookup
