import PhysicalPnp.HistoryWriterTransitions

/-! The finite control for the remaining verifier clauses, including public
raw bits, the delimiter, variable-length certificate flags and data, and the
terminal readout. Row zero covers exactly the named initial layout when
depth equals input length plus witness bound plus right blank count. -/
namespace PhysicalPnp.HistoryWriter.Loader

open RecordProgram RecordCode Transitions

abbrev Lit := RecordCode.Literal Reg

def flag (offset : ℕ) (s : Bool) : Lit := ⟨[⟨[.col],offset⟩],s⟩
def datum (s : Bool) : Lit := ⟨[⟨[.col],0⟩,⟨[],0⟩],s⟩

def isZero (r : Reg) (yes no : Form Reg) : Form Reg :=
  .on .origin (fun _ right=>!(right r)) yes no

def boundary : Form Reg :=
  .loop .col .witness (isZero .col .empty (.clause [flag 1 false,flag 0 true]))

def fixed (D : LocalDevice) (e : D.State≃Fin k) (head : Bool) (m : Mark)
    (cols : List Reg) (offset : ℕ) : Form Reg :=
  .clause [cell [] 0 cols offset (e (D.load head m)) true]

def left (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  .loop .col .depth (fixed D e false .blank [.col] 0)

def rawBit (D : LocalDevice) (e : D.State≃Fin k) (head : Bool) : Form Reg :=
  .on .col (fun m _=>decide (m=.bit true)) (fixed D e head (.bit true) [.depth,.col] 0)
    (fixed D e head (.bit false) [.depth,.col] 0)

def inputs (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  .loop .col .input (isZero .col (rawBit D e true) (rawBit D e false))

def delimiter (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  isZero .input (fixed D e true .delimiter [.depth,.input] 0)
    (fixed D e false .delimiter [.depth,.input] 0)

def certRow (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  let h (m : Mark):=cell [] 0 [.depth,.input,.col] 1 (e (D.load false m)) true
  many [.clause [flag 1 true,h .blank],.clause [flag 1 false,datum true,h (.bit false)],
    .clause [flag 1 false,datum false,h (.bit true)]]

def certificates (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  .loop .col .witness (certRow D e)

def right (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  .loop .col .blanks (fixed D e false .blank [.depth,.input,.witness,.col] 1)

def outputs (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  eachForm (fun q=>if D.read (e.symm q) then .empty else
    .clause [cell [.depth] 0 [] 0 q false])

def program (D : LocalDevice) (e : D.State≃Fin k) : Form Reg :=
  many [boundary,left D e,inputs D e,delimiter D e,certificates D e,right D e,
    Transitions.program e D.tick,outputs D e]

private theorem checked_output (D : LocalDevice) (e : D.State≃Fin k) :
    (outputs D e).Safe ∧ ∀r,¬(outputs D e).changes r := by
  constructor
  · rw [outputs,each_safe]; intro q; split <;> trivial
  · intro r; apply each_quiet; intro q; split <;> exact id

theorem safe (D : LocalDevice) (e : D.State≃Fin k) : (program D e).Safe := by
  simp [program,boundary,left,inputs,isZero,rawBit,fixed,delimiter,certificates,certRow,right,
    Form.Safe,Form.changes,Transitions.safe,(checked_output D e).1]

theorem changed (D : LocalDevice) (e : D.State≃Fin k) (r : Reg) (h : (program D e).changes r) :
    r = Reg.row ∨ r = Reg.col := by
  by_contra! ne
  simp [program,boundary,left,inputs,isZero,rawBit,fixed,delimiter,certificates,certRow,right,
    Form.changes,ne,Transitions.quiet r ne.1 ne.2,(checked_output D e).2 r] at h

theorem isZero_raw (x : Word) (a : Reg→ℕ) (r : Reg) (yes no : Form Reg) (z : a .origin=0) :
    (isZero r yes no).raw x a=if a r=0 then yes.raw x a else no.raw x a := by
  simp only [isZero,Form.raw,Nested.testAt,z,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt]
  simp

theorem flag_raw (d : ℕ) (s : Bool) (a : Reg→ℕ) : (flag d s).raw a=(Tuple.field (a .col+d) [],s) := by
  simp [flag,RecordCode.Literal.raw,spelling,Field.total]

theorem datum_raw (s : Bool) (a : Reg→ℕ) : (datum s).raw a=(Tuple.field (a .col) (Tuple.field 0 []),s) := by
  simp [datum,RecordCode.Literal.raw,spelling,Field.total]

theorem layout_at (x : Word) (i : Fin x.length) : layout x [] (i.val:ℤ)=.bit x[i.val] := by
  simp [layout,List.getElem?_append_left (show i.val<(x.map Mark.bit).length by simp),
    List.getElem?_eq_getElem,i.isLt]

end PhysicalPnp.HistoryWriter.Loader
