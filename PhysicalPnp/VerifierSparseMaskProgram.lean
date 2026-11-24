import PhysicalPnp.VerifierSparseMaskDigits
import PhysicalPnp.OracleCertificateEnumerationProgram

/-! Fixed six-stack search controller. Four tracks retain the raw file and
the mixed-radix counter while the last two form the verifier's work tape. -/
namespace PhysicalPnp.VerifierSparseMask
open OracleCertificateEnumeration (Reg row edits bit blank delim top_row edit_row keeps drops pushes puts)
open OracleCertificateEnumeration.Parallel
open OracleCertificateEnumeration.Stack (Bank)

def digit : Digit→Symbol a | none=>blank | some b=>bit b
def readDigit : Symbol a→Digit | .inl (.bit b)=>some b | _=>none
@[simp] theorem digit_read (d : Digit) : readDigit (digit (a:=a) d)=d := by cases d <;> rfl

/-- Carry out, followed by the replacement symbol. A fixed zero passes a carry. -/
def add : Bool→Digit→Bool×Digit
  | false,d=>(false,d)
  | true,none=>(true,none)
  | true,some b=>(b,some (!b))

def increment (carry : Bool) : List Digit→Bool×List Digit
  | []=>(carry,[])
  | d::ds=>let c:=add carry d; let p:=increment c.1 ds; (p.1,c.2::p.2)

@[simp] theorem no_carry (ds : List Digit) : increment false ds=(false,ds) := by
  induction ds <;> simp_all [increment,add]

theorem overflow (ds : List Digit) :
    (if (increment true ds).1 then none else some (increment true ds).2)=bump ds := by
  induction ds with
  | nil=>rfl
  | cons d ds ih =>
    cases d with
    | none => cases h:increment true ds with | mk c r=> cases c <;> simp [increment,add,bump,h,←ih]
    | some b=>cases b with
      | false=>simp [increment,add,bump]
      | true=>cases h:increment true ds with | mk c r=> cases c <;> simp [increment,add,bump,h,←ih]

@[simp] theorem increment_length (ds : List Digit) (c : Bool) : (increment c ds).2.length=ds.length := by
  induction ds generalizing c with | nil=>rfl | cons d ds ih=>simp [increment,ih]

inductive Phase (q a : ℕ) where
  | reverse | label (m : VerifierMaskSlots.Phase) | maskCopy | fileCopy
  | simulate (state : Fin (q+1)) | west (state : Control q) (saved : Symbol a)
  | clean | advance (carry : Bool) | handoff (overflow : Bool) | report | erase
  deriving Fintype

def resume : Control q→Phase q a ⊕ Bool
  | .live j=>.inl (.simulate j) | .halt true=>.inl .report | .halt false=>.inl .clean

def graph (D : Machine) : Graph Reg (Symbol D.workSymbols) (Phase D.extraStates D.workSymbols)
  | .reverse,o=>match o .raw with
    | some z=>(.inl .reverse,edits (a:=pop) (c:=push z))
    | none=>(.inl (.label .top),edits)
  | .label m,o=>match o .count with
    | some (.inl (.bit b))=>(.inl (.label (VerifierMaskSlots.next m b)),
        edits (a:=push (bit b)) (b:=push (digit (if m=.sign then some false else none))) (c:=pop))
    | _=>(.inl .maskCopy,edits)
  | .maskCopy,o=>match o .unary with
    | some z=>(.inl .maskCopy,edits (b:=pop) (d:=push z) (f:=push (bit (flag (readDigit z)))))
    | none=>(.inl .fileCopy,edits (f:=push delim))
  | .fileCopy,o=>match o .raw with
    | some z=>(.inl .fileCopy,edits (a:=pop) (c:=push z) (f:=push z))
    | none=>(.inl (.simulate 0),edits)
  | .simulate q,o=>
    let op:=D.transition q ((o .right).getD blank)
    match op.move with
    | .stay=>(resume op.control,edits (f:=put op.write))
    | .right=>(resume op.control,edits (e:=push op.write) (f:=pop))
    | .left=>(.inl (.west op.control ((o .left).getD blank)),edits (e:=pop) (f:=put op.write))
  | .west q z,_=>(resume q,edits (f:=push z))
  | .clean,o=>if (o .left).isNone && (o .right).isNone then (.inl (.advance true),edits)
    else (.inl .clean,edits (e:=pop) (f:=pop))
  | .advance c,o=>match o .temp with
    | none=>(.inl (.handoff c),edits)
    | some z=>let a:=add c (readDigit z)
              (.inl (.advance a.1),edits (a:=push ((o .count).getD blank))
                (b:=push (digit a.2)) (c:=pop) (d:=pop))
  | .handoff false,_=>(.inl .maskCopy,edits)
  | .handoff true,_=>(.inl .erase,edits)
  | .report,o=> match o .temp with
    | some z=>(.inl .report,edits (b:=push (bit (flag (readDigit z)))) (d:=pop))
    | none=>(.inr true,edits (b:=push delim))
  | .erase,o=> match o .unary with
    | some _=>(.inl .erase,edits (b:=pop))
    | none=>(.inr false,edits (b:=push delim))

def bank (raw : Word) (digits : List Digit) (seen : Word) (front : List Digit) (l r : List (Symbol a)) :
    Bank Reg (Symbol a) := row (raw.map bit) (digits.map digit) (seen.map bit) (front.map digit) l r

def Runs (D : Machine) (q : Phase D.extraStates D.workSymbols ⊕ Bool) (a : Bank Reg (Symbol D.workSymbols))
    (cap : ℕ) (k : Phase D.extraStates D.workSymbols ⊕ Bool) (b : Bank Reg (Symbol D.workSymbols)) :=
  ∃t≤cap,Path (graph D) q a t k b

theorem Runs.zero (D : Machine) (q a) : Runs D q a 0 q a := ⟨0,le_rfl,.nil ..⟩
theorem Runs.one (D : Machine) (q a k b) (h : next (graph D) q a=(k,b)) : Runs D (.inl q) a 1 k b :=
  ⟨1,le_rfl,.step (by rw [h]; exact .nil ..)⟩
theorem Runs.join {D : Machine} {q a t k b s j c} (f : Runs D q a t k b) (g : Runs D k b s j c) :
    Runs D q a (t+s) j c :=
  let ⟨u,hu,p⟩:=f
  let ⟨v,hv,q⟩:=g
  ⟨u+v,Nat.add_le_add hu hv,p.join q⟩
theorem Runs.mono {D : Machine} {q a t k b u} (h : Runs D q a t k b) (bound : t≤u) : Runs D q a u k b :=
  let ⟨j,hj,p⟩:=h
  ⟨j,hj.trans bound,p⟩

end PhysicalPnp.VerifierSparseMask
