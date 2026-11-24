import PhysicalPnp.FixedSearchNativeLookupEncoding
import PhysicalPnp.FixedSearchNative
import PhysicalPnp.FixedSearchProgram

/-! One ordinary tape machine fetches a whole instruction from a program
supplied as binary data. Next control, written symbol and head direction
are recovered, including unbounded numeric state and alphabet labels. -/
namespace PhysicalPnp.FixedSearchNativeLookup

open OracleCertificateEnumeration (Reg)
open FixedSearch

private noncomputable abbrev serial := OracleCertificateEnumeration.Parallel.code Reg.raw graph
private def first : OracleCertificateEnumeration.Parallel.Mode Reg Mark Mode Bool :=
  .scan .load Finset.univ (fun _=>none)

noncomputable def machine := OracleCertificateEnumeration.Stack.machine serial first Reg.raw Mark.bit
noncomputable def output : Symbol machine.workSymbols → Mark := FixedSearchNative.display serial first Reg.raw Mark.bit Reg.count id

def actions (n : ℕ) := (2*n+2)*21
def budget (n : ℕ) := 1+actions n*(2*(n+actions n)+3)

/-- A uniform quadratic bound in actual bits on the ordinary input tape. -/
theorem budget_eq (n : ℕ) : budget n = 3612*n^2+7266*n+3655 := by unfold budget actions; ring

/-- Every binary input terminates. A true halt returns its complete chosen
payload in the standard fresh output convention, even for an empty payload. -/
theorem native (data : Word) : ∃t≤budget data.length,
    (machine.run (machine.initial data []) t).control=.halt (scan data).1 ∧
    MachineReduction.Fresh machine output (scan data).2 (machine.run (machine.initial data []) t) := by
  obtain ⟨out,k,small,path,spelled⟩ := control data
  have compiled := OracleCertificateEnumeration.Parallel.transfer Reg.raw _ path
  obtain ⟨t,within,halt,fresh⟩ := FixedSearchNative.compiled_output serial first Reg.raw Mark.bit data _ _ _ out
    compiled Reg.count id (by simpa using spelled)
  refine ⟨t,within.trans ?_,halt,fresh⟩
  unfold budget actions
  rw [FixedSearchNative.register_count]
  gcongr

noncomputable def clock : Polynomial ℕ := 3612*Polynomial.X^2+7266*Polynomial.X+3655

theorem writes : MachineReduction.Writes (fun data=>(scan data).2) := by
  refine ⟨machine,output,clock,FixedSearchNative.display_blank ..,?_⟩
  intro data
  obtain ⟨t,cheap,halt,fresh⟩ := native data
  exact ⟨t,by simpa [budget_eq,clock] using cheap,_,halt,fresh⟩

def direction : Direction → Word
  | .left => [false,false] | .stay => [false,true] | .right => [true,false]

def parseDirection : Word → Option Direction
  | [false,false] => some .left | [false,true] => some .stay | [true,false] => some .right | _ => none

def count : Word → Option (ℕ × Word)
  | [] => none | false::xs => some (0,xs) | true::xs => (count xs).map (fun rc=>(rc.1+1,rc.2))

@[simp] theorem count_tally (r : ℕ) (xs : Word) : count (tally r xs)=some (r,xs) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [tally,count,ih]

def instruction (v : Program.Instruction) := tally v.next (tally v.write (direction v.move))

def parseInstruction (data : Word) : Option Program.Instruction := do
  let (q,tail) ← count data
  let (w,tail) ← count tail
  let d ← parseDirection tail
  pure ⟨d,q,w⟩

@[simp] theorem parse_instruction (v : Program.Instruction) : parseInstruction (instruction v)=some v := by
  obtain ⟨d,q,w⟩ := v
  cases d <;> simp [instruction,parseInstruction,direction,parseDirection]

theorem instruction_length (v : Program.Instruction) : (instruction v).length=v.next+v.write+4 := by
  obtain ⟨d,q,w⟩ := v
  cases d <;> simp [instruction,direction] <;> omega

def image (tab : Program.Table) : Matrix := tab.map (List.map instruction)

private theorem select_image (tab : Program.Table) (r c : ℕ) : select (image tab) r c=
    ((tab[r]?.getD [])[c]?).map instruction := by
  simp only [select,image,List.getElem?_map]
  cases eq : tab[r]? with
  | none => simp
  | some row => simp [List.getElem?_map]

/-- The same fixed physical machine reads every competitor's finite table. -/
theorem fetch (tab : Program.Table) (r c : ℕ) :
    ((parseInstruction (scan (request (image tab) r c)).2).getD Program.fallback)=Program.lookup tab r c := by
  rw [scan_request,select_image,Program.lookup]
  cases (tab[r]?.getD [])[c]? with
  | none => rfl
  | some v => exact congrArg (fun a=>a.getD Program.fallback) (parse_instruction v)

def sourceRequest (M : Machine) (q : Fin (M.extraStates+1)) (a : Symbol M.workSymbols) :=
  request (image (Program.source M)) q.val (Program.symbol a)

private theorem source_selected (M : Machine) (q : Fin (M.extraStates+1)) (a : Symbol M.workSymbols) :
    scan (sourceRequest M q a)=(true,instruction (Program.encodeAction (M.transition q a))) := by
  rw [sourceRequest,scan_request,select_image]
  simp only [Program.source,Program.symbol,List.getElem?_ofFn,dif_pos q.isLt,Option.getD_some,
    dif_pos ((ConeLoader.symbolIndex _ a).isLt),Fin.eta,Equiv.symm_apply_apply]
  rfl

/-- A native fetch reads the requested transition from the input and writes
all of its fields to physical tape. Its table is independent of M, q and a. -/
theorem native_source (M : Machine) (q : Fin (M.extraStates+1)) (a : Symbol M.workSymbols) :
    let u := sourceRequest M q a
    ∃t≤budget u.length,(machine.run (machine.initial u []) t).control=.halt true ∧
      MachineReduction.Fresh machine output (instruction (Program.encodeAction (M.transition q a))) (machine.run (machine.initial u []) t) := by
  simpa only [source_selected] using native (sourceRequest M q a)

theorem source_size (M : Machine) (q : Fin (M.extraStates+1)) (a : Symbol M.workSymbols) :
    (sourceRequest M q a).length≤matrixSize (image (Program.source M))+M.extraStates+M.workSymbols+5 := by
  rw [sourceRequest,request_length,Program.symbol]
  have h := (ConeLoader.symbolIndex M.workSymbols a).isLt
  have g := q.isLt
  omega

/-- The decoded output supplies the complete transition used by the existing
interpreter. The unbounded tape lookup and update are still list operations here. -/
theorem step_fetch (tab : Program.Table) (input : Word) (s : Program.State) (r : ℕ) (live : s.pc=r+2) :
    Program.step tab input s =
      let u := request (image tab) r (Program.readCell input s.pos s.writes)
      let v := (parseInstruction (scan u).2).getD Program.fallback
      ⟨v.next,s.pos+v.move.offset,(s.pos,v.write)::s.writes⟩ := by
  simp only [Program.step,live,fetch]

example : scan (request [[],[[],[true,false,true]]] 1 1) = (true,[true,false,true]) := by decide
example : scan (request [[],[[],[true,false,true]]] 1 0) = (true,[]) := by decide
example : scan (request [[],[[],[true,false,true]]] 0 0) = (false,[]) := by decide

end PhysicalPnp.FixedSearchNativeLookup
