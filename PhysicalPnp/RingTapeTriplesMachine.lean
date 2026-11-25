import PhysicalPnp.RingTapeTriples
import PhysicalPnp.RingTapeTriplesSweep

/-! The native writer makes four passes over the actual packed unary
spelling. One pass measures the number of dense names. Three passes print
stages, endpoint pins, and literal gates in the compiler's order. -/
namespace PhysicalPnp.RingTapeTriples
namespace Native

open RingTape HistoryWriter.Stream

inductive Counter | name | extent | stage | occ deriving DecidableEq, Fintype, Repr
inductive Reg | read | scratch | cell (r : Counter) deriving DecidableEq, Fintype

def registers : List Reg := [.read,.scratch,.cell .name,.cell .extent,.cell .stage,.cell .occ]
theorem covers_reg (r : Reg) : r∈registers := by cases r with
  | read | scratch => decide
  | cell r => cases r <;> decide

structure Memory where
  reg : Counter→ℕ
  out : Word

def observe (s : Bank Reg) : Memory := ⟨fun r => s.reg (.cell r),s.out⟩

inductive Cmd
  | inc (c : Counter)
  | clear (c : Counter)
  | maximize
  | constant (n : ℕ)
  | field (r : Counter) (tag : ℕ)

def Cmd.perform : Cmd → ℕ → Memory → Memory
  | .inc c,_,s => ⟨Function.update s.reg c (s.reg c+1),s.out⟩
  | .clear c,_,s => ⟨Function.update s.reg c 0,s.out⟩
  | .maximize,L,s => ⟨Function.update s.reg .extent (if s.reg .extent<s.reg .name then min L (s.reg .name) else s.reg .extent),s.out⟩
  | .constant n,_,s => ⟨s.reg,s.out++RingTapeSource.unary n⟩
  | .field r tag,L,s => ⟨s.reg,s.out++RingTapeSource.unary (12*min L (s.reg r)+tag)⟩

def Cmd.program : Cmd → Program Reg
  | .inc c => RingTape.inc (.cell c)
  | .clear c => RingTape.clear (.cell c)
  | .maximize => branch (.cell .extent) (fun v=>v.right (some (.cell .name)))
      (clone (.cell .name) (.cell .extent) (by decide)) skip
  | .constant n => textProgram (RingTapeSource.unary n)
  | .field r tag => unaryField (.cell r) .scratch (by simp) 12 tag

private theorem sample_update (s : Bank Reg) (c : Counter) (j : ℕ) :
    observe (HistoryWriter.Stream.set s (.cell c) j)=⟨Function.update (observe s).reg c j,s.out⟩ := by
  unfold observe HistoryWriter.Stream.set
  congr 1; funext i; by_cases h:i=c
  · subst i; simp
  · simp [h,Function.update_of_ne]

theorem Cmd.value (cmd : Cmd) (w : Word) (s : Bank Reg) :
    observe (cmd.program.run w s)=cmd.perform w.length (observe s) := by
  cases cmd with
  | inc c => exact sample_update ..
  | clear c => exact sample_update ..
  | maximize =>
    have raw : (view w s (.cell .extent)).right (some (.cell .name))=
        decide (s.reg (.cell .extent)<s.reg (.cell .name)) := rfl
    simp only [Cmd.program,branch,raw]
    by_cases h : s.reg (.cell .extent)<s.reg (.cell .name)
    · rw [if_pos (decide_eq_true h)]
      change observe (HistoryWriter.Stream.set _ _ _)=_
      rw [sample_update];simp [Cmd.perform,observe,h,Nat.min_comm]
    · simp [h,skip,Cmd.perform,observe,Function.update_eq_self]
  | constant k => simp [Cmd.program,textProgram_run,Cmd.perform,observe]
  | field c tag =>
    rw [Cmd.program,unaryField_run]
    simp [observe,Cmd.perform,Function.update_of_ne]

def commands : List Cmd → Program Reg
  | [] => skip
  | c::cs => seq c.program (commands cs)

theorem Cmd.safe (op : Cmd) : Reg.read∉op.program.changed := by
  cases op <;> simp [Cmd.program,RingTape.inc,RingTape.clear,branch,clone,skip]

theorem commands_safe (ops : List Cmd) : Reg.read∉(commands ops).changed := by
  induction ops with
  | nil => simp [commands,skip]
  | cons c cs ih => simp [commands,seq,c.safe,ih]

def perform (L : ℕ) (s : Memory) (ops : List Cmd) := ops.foldl (fun a c=>c.perform L a) s

theorem commands_value (ops : List Cmd) (w : Word) (s : Bank Reg) :
    observe ((commands ops).run w s)=perform w.length (observe s) ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons a as ih =>
    change observe ((commands as).run w (a.program.run w s))=_
    rw [ih,a.value];rfl

inductive Phase | top | row | sign | digit (s : Bool) | done deriving DecidableEq, Fintype
inductive Token | silent | beginRow | endRow | beginName | digit | literal (s : Bool) deriving Repr
inductive Pass | extent | stages | pins | gates deriving DecidableEq, Repr

def phases : List Phase := [.top,.row,.sign,.digit false,.digit true,.done]
theorem covers_phase (q : Phase) : q∈phases := by cases q with
  | top | row | sign | done => decide
  | digit b => cases b <;> decide

def dispatch : Phase → Bool → Phase × Token
  | .top,true => (.row,.beginRow)
  | .top,false => (.done,.silent)
  | .row,true => (.sign,.silent)
  | .row,false => (.top,.endRow)
  | .sign,s => (.digit s,.beginName)
  | .digit s,true => (.digit s,.digit)
  | .digit s,false => (.row,.literal s)
  | .done,_ => (.done,.silent)

def stageOps (offset : ℕ) : List Cmd := [.field .stage (7+offset),.field .stage (6+offset),.constant 1]
def pinOps (b : Bool) : List Cmd := [.field .stage (if b then 7 else 6),.constant 1,.constant 2]
def gateOps (s : Bool) : List Cmd :=
  [.field .occ 8,.field .occ 9,.field .name (if s then 4 else 5),
   .field .occ 8,.field .stage 7,.field .stage 18,
   .field .occ 9,.field .stage 6,.field .occ 10]

def ops (p : Pass) : Token → List Cmd
  | .silent => []
  | .beginName => [.clear .name]
  | .digit => [.inc .name]
  | .beginRow => match p with | .stages => stageOps 0 | .pins => pinOps false | _ => []
  | .endRow => (if p=.pins then pinOps true else []) ++ [.inc .stage]
  | .literal s => (match p with
      | .extent => [.inc .name,.maximize]
      | .stages => stageOps 12
      | .gates => gateOps s
      | .pins => []) ++ [.inc .stage,.inc .occ]

def action (p : Pass) (q : Phase) (b : Bool) := commands (ops p (dispatch q b).2)

def scanner (p : Pass) : Program Reg :=
  Sweep.program .read .top (fun q b=>(dispatch q b).1) (action p)
    (fun _ _ => commands_safe _) phases covers_phase registers covers_reg

def zeros := commands [.clear .name,.clear .extent,.clear .stage,.clear .occ]

def variableRow (r : Reg) (h : r≠.scratch) : Program Reg := seq (unaryField r .scratch h 12 5)
  (seq (unaryField r .scratch h 12 4) (textProgram (RingTapeSource.unary 1)))

def dataBody : Program Reg := branch .read (fun v=>v.right (some (.cell .extent)))
  (variableRow .read (by decide)) skip

private theorem data_safe : Reg.read∉dataBody.changed := by simp [dataBody,branch,variableRow,seq,skip]

def dataRows := forInput .read dataBody data_safe

def anchorBytes : Word := ([0,1,2,0,1,3,0,2,3] : List ℕ).flatMap RingTapeSource.unary

def runPass (p : Pass) := seq zeros (scanner p)
def machine : Program Reg := seq (textProgram anchorBytes)
  (seq (runPass .extent) (seq dataRows (seq (runPass .stages) (seq (runPass .pins) (runPass .gates)))))

def write (w : Word) : Word := (machine.run w (zero Reg)).out

theorem writes : MachineReduction.Writes write := RingTape.writes machine

end Native
end PhysicalPnp.RingTapeTriples
