import PhysicalPnp.HistoryWriterLoader
import PhysicalPnp.HistoryWriterLogical

/-! Complete length-uniform native construction of an ordinary binary SAT
file for every finite verifier, with polynomial witness and runtime bounds.
The initial row is segmented to avoid subtraction from a live coordinate.
The file uses the self-delimiting tuple spelling rather than ordinal names. -/
namespace PhysicalPnp.HistoryWriter.Native

open RecordProgram RecordCode Transitions Nested

private theorem fixed_eq (D : LocalDevice) (e : D.State≃Fin k) (b : Bool) (m : Mark)
    (cols : List Reg) (off : ℕ) (x : Word) (a : Reg→ℕ) :
    (Loader.fixed D e b m cols off).raw x a=
    Logical.unit (Logical.node 0 ((cols.map a).sum+off) (e (D.load b m))) := by
  simp [Loader.fixed,Form.raw,Logical.unit,Logical.node]

theorem boundary_eq (x : Word) (a : Reg→ℕ) (w : ℕ) (size : a .witness=w) (z : a .origin=0) :
    Loader.boundary.raw x a=Logical.boundary w := by
  simp [Loader.boundary,Form.raw,size,Logical.boundary,LocalCNF.each,Loader.isZero_raw,
    Function.update_apply,z,Loader.flag_raw,Logical.flags]

theorem left_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d : ℕ) (size : a .depth=d) :
    (Loader.left D e).raw x a=Logical.left D e d := by
  simp [Loader.left,Logical.left,LocalCNF.each,Form.raw,fixed_eq,Function.update_apply,size]

private theorem raw_bit (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (i : Fin x.length)
    (b : Bool) (size : a .col=i.val) :
    (Loader.rawBit D e b).raw x a=Logical.unit (Logical.node 0 (a .depth+i.val) (e (D.load b (.bit (x.get i))))) := by
  have cell:=Loader.layout_at x i
  cases bit : x.get i <;>
    simp [Loader.rawBit,Form.raw,testAt,size,cell,←List.get_eq_getElem,bit,fixed_eq]

theorem inputs_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d : ℕ)
    (size : a .depth=d) (len : a .input=x.length) (z : a .origin=0) :
    (Loader.inputs D e).raw x a=Logical.inputs D e x d := by
  simp only [Loader.inputs,Form.raw,len,Logical.inputs,LocalCNF.each]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [Loader.isZero_raw _ _ _ _ _ (by simpa using z)]
  have v : (Function.update a Reg.col i.val) Reg.col=i.val := by simp
  simp only [Fin.coe_cast,v]
  by_cases h : i.val=0
  · rw [if_pos h,raw_bit _ _ _ _ i true v]
    simp [h,size,Function.update_apply]
  · rw [if_neg h,raw_bit _ _ _ _ i false v]
    simp [h,size,Function.update_apply]

theorem delimiter_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d : ℕ)
    (size : a .depth=d) (len : a .input=x.length) (z : a .origin=0) :
    (Loader.delimiter D e).raw x a=Logical.delimiter D e x.length d := by
  by_cases h : x.length=0 <;>
    simp [Loader.delimiter,Loader.isZero_raw _ _ _ _ _ z,fixed_eq,Logical.delimiter,len,size,h]

theorem cert_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d w : ℕ)
    (size : a .depth=d) (len : a .input=x.length) (cap : a .witness=w) :
    (Loader.certificates D e).raw x a=Logical.cert D e x.length w d := by
  simp [Loader.certificates,Loader.certRow,Form.raw,Logical.cert,Logical.certRow,
    LocalCNF.each,Function.update_apply,Loader.flag_raw,Loader.datum_raw,Logical.flags,
    Logical.data,Logical.node,size,len,cap,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem right_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d w z : ℕ)
    (size : a .depth=d) (len : a .input=x.length) (cap : a .witness=w) (blank : a .blanks=z) :
    (Loader.right D e).raw x a=Logical.right D e x.length w d z := by
  simp [Loader.right,Logical.right,LocalCNF.each,Form.raw,fixed_eq,Function.update_apply,
    size,len,cap,blank,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem outputs_eq (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (a : Reg→ℕ) (d : ℕ) (size : a .depth=d) :
    (Loader.outputs D e).raw x a=Logical.outputs D e d := by
  simp only [Loader.outputs,each_raw,Logical.outputs,LocalCNF.each]
  congr 1
  apply congrArg List.ofFn
  funext q
  cases h : D.read (e.symm q) <;> simp [Form.raw,h,size,Logical.node]

/-- The program's sequence of raw clauses agrees clause for clause with all
eight public segments, including empty witness bounds and empty raw inputs. -/
theorem emits (D : LocalDevice) (e : D.State≃Fin k) (x : Word) (w d z : ℕ) :
    (Loader.program D e).raw x (initial x.length d (2*d-1) w z)=Logical.raw D e x w d z := by
  let a:=initial x.length d (2*d-1) w z
  simp only [Loader.program,raw_many,List.flatMap_cons,List.flatMap_nil,List.append_nil,Logical.raw]
  rw [boundary_eq x a w rfl rfl,left_eq D e x a d rfl,inputs_eq D e x a d rfl rfl rfl,
    delimiter_eq D e x a d rfl rfl rfl,cert_eq D e x a d w rfl rfl rfl,
    right_eq D e x a d w z rfl rfl rfl rfl,Transitions.raw_eq e D.tick x a d rfl rfl,
    outputs_eq D e x a d rfl]
  simp [List.append_assoc]

/-- All names and all signed records are written on a fresh native output
track before the head halts at the origin. -/
theorem writes (D : LocalDevice) (e : D.State≃Fin k) (s t z : Polynomial ℕ) :
    MachineReduction.Writes (fun x=>Logical.file D e x (s.eval x.length)
      (t.eval x.length+1) (z.eval x.length)) := by
  have run:=writer (Loader.program D e) (Loader.safe D e) (Loader.changed D e)
    (t+1) (2*t+1) s z
  convert run using 1
  funext x
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat]
  rw [show 2*t.eval x.length+1=2*(t.eval x.length+1)-1 by omega,emits]
  rfl

/-- A runtime of v+n+w+1 leaves room for all input and certificate marks
inside the initial observation cone, with an explicitly polynomial right
blank segment. This same file is handled by Logical.parse. -/
theorem verifier (V : Machine) (s t : Polynomial ℕ) :
    MachineReduction.Writes (fun x=>
      let n:=x.length
      let w:=s.eval n
      let v:=t.eval n
      Logical.file V.device (HistoryCNF.siteIndex V) x w (2*(v+n+w+1)+1) (2*v+n+w+3)) := by
  have run:=writes V.device (HistoryCNF.siteIndex V) s (2*(t+Polynomial.X+s+1)) (2*t+Polynomial.X+s+3)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_one] at run
  exact run

end PhysicalPnp.HistoryWriter.Native
