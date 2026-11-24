import PhysicalPnp.ShellGridWriterGeometry
import PhysicalPnp.ShellCursorUniform

/-! A fixed cursor program writes the shell array and then starts an arbitrary
continuation. Wall flags are read from cursor coincidences with two numeric
markers. Reading the first digit's raw tape square supplies the input mark. -/
namespace PhysicalPnp.ShellGridWriter

open ShellCursor ShellSerial
open private projectView body_store local_store one leftPos work from PhysicalPnp.ShellCursorSizing

inductive Reg (k : ℕ) where
  | zero | limit | address | digit (i : Fin k)
  deriving DecidableEq, Fintype

def regs (limit addr : ℕ) (digits : Fin k → ℕ) : Reg k → ℕ
  | .zero => 0
  | .limit => limit
  | .address => addr
  | .digit i => digits i

def positions (d m : ℕ) : Reg (d+1) → ℕ :=
  regs (m+1) (volume (d+1) m) (fun _=>0)

inductive Mode (k : ℕ) (A Q : Type) where
  | low
  | high (lo : Fin k → Bool)
  | input (lo hi : Fin k → Bool)
  | write (hi : Fin k → Bool) (cell : Square k A)
  | adjust (hi : Fin k → Bool) (axes : Fin (k+1))
  | body (q : Q)
  deriving Fintype

def within : Q ⊕ Bool → Mode k A Q ⊕ Bool
  | .inl q => .inl (.body q)
  | .inr v => .inr v

def axis (axes : Fin (k+1)) (pos : 0<axes.val) : Fin k :=
  ⟨axes.val-1,by have := axes.isLt; omega⟩

def program (D : Device (d+1) A) (P : Program R (Square (d+1) A) Q) :
    Program (Reg (d+1) ⊕ R) (Square (d+1) A) (Mode (d+1) A Q) where
  start := .low
  blank := none
  select
    | .low => .inl .zero
    | .high _ => .inl .limit
    | .input _ _ => .inl (.digit 0)
    | .write _ _ => .inl .address
    | .adjust _ l => if h:0<l.val then .inl (.digit (axis l h)) else .inl .zero
    | .body q => .inr (P.select q)
  act
    | .low, v => ⟨v.work,.stay,.inl (.high (fun i=>v.here (.inl (.digit i))))⟩
    | .high lo, v => ⟨v.work,.stay,.inl (.input lo (fun i=>v.here (.inl (.digit i))))⟩
    | .input lo hi, v => ⟨v.work,.stay,.inl (.write hi (square D lo hi v.raw))⟩
    | .write hi value, _ => ⟨value,.right,.inl (.adjust hi (Fin.last (d+1)))⟩
    | .adjust hi l, v =>
      if h:0<l.val then
        let i := axis l h
        let next : Mode (d+1) A Q := .adjust hi i.castSucc
        match motion hi i with
        | .keep => ⟨v.work,.stay,.inl next⟩
        | .bump => ⟨v.work,.right,.inl next⟩
        | .clear => if v.zero then ⟨v.work,.stay,.inl next⟩ else ⟨v.work,.left,.inl (.adjust hi l)⟩
      else ⟨v.work,.stay,.inl (if finished hi then .body P.start else .low)⟩
    | .body q, v =>
      let a := P.act q (projectView v)
      ⟨a.write,a.move,within a.next⟩

section
variable [DecidableEq R] (D : Device (d+1) A) (P : Program R (Square (d+1) A) Q)
variable (x w : Word)

theorem body_path (ls : Reg (d+1) → ℕ) {a b : Bank R (Square (d+1) A)}
    {q stop : Q ⊕ Bool} {t : ℕ} (p : Path P x w q a t stop b) :
    Path (program D P) x w (within q) (Sizing.pack ls a) t (within stop) (Sizing.pack ls b) := by
  induction p with
  | nil => exact .nil _ _
  | @step q b t stop c _ ih =>
    apply Path.step
    let act := P.act q (view x w b (P.select q))
    change Path _ _ _ (within act.next) (store (Sizing.pack ls b) (.inr (P.select q))
      ⟨act.write,act.move,within act.next⟩) _ _ _
    rw [body_store ls b (P.select q) act (within act.next)]
    exact ih

end

theorem stay [DecidableEq R] (ls : Reg k→ℕ) (b : Bank R W) (r : Reg k) (next : K⊕Bool) :
    store (Sizing.pack ls b) (.inl r) ⟨b.mem (ls r),.stay,next⟩=Sizing.pack ls b := by
  simpa [advance,Function.update_eq_self] using local_store ls b r .stay next

theorem digit_store [DecidableEq R] (limit addr : ℕ) (ds : Fin k→ℕ) (b : Bank R W)
    (i : Fin k) (dir : Direction) (next : K⊕Bool) :
    store (Sizing.pack (regs limit addr ds) b) (.inl (.digit i)) ⟨b.mem (ds i),dir,next⟩=
      Sizing.pack (regs limit addr (Function.update ds i (advance dir (ds i)))) b := by
  rw [show b.mem (ds i)=b.mem (regs limit addr ds (.digit i)) from rfl,local_store]
  congr 1
  funext r
  cases r with
  | digit j => by_cases eq:j=i <;> simp [Function.update_apply,regs,eq]
  | _ => simp [Function.update_apply,regs]

theorem address_store [DecidableEq R] (limit addr : ℕ) (ds : Fin k→ℕ) (b : Bank R W)
    (v : W) (next : K⊕Bool) :
    store (Sizing.pack (regs limit addr ds) b) (.inl .address) ⟨v,.right,next⟩=
      Sizing.pack (regs limit (addr+1) ds) {b with mem:=Function.update b.mem addr v} := by
  unfold store Sizing.pack
  congr 1
  funext r
  cases r with
  | inr r => simp [Function.update_apply]
  | inl r => cases r <;> simp [Function.update_apply,regs,advance]

section
variable [DecidableEq R] (D : Device (d+1) A) (P : Program R (Square (d+1) A) Q)
variable (x w : Word)

theorem write_cell (p : Coord (d+1) m) (addr : ℕ) (b : Bank R (Square (d+1) A)) :
    Path (program D P) x w (.inl .low)
      (Sizing.pack (regs (m+1) addr (fun i=>(p i).val)) b) 4
      (.inl (.adjust (upper p) (Fin.last (d+1))))
      (Sizing.pack (regs (m+1) (addr+1) (fun i=>(p i).val))
        {b with mem:=Function.update b.mem addr (entry D x w p)}) := by
  let ls := regs (m+1) addr (fun i=>(p i).val)
  have lo : (fun i : Fin (d+1)=>decide (0=(p i).val))=lower p := by
    funext i; apply Bool.eq_iff_iff.mpr; simp only [lower,decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]; exact eq_comm
  have hi : (fun i : Fin (d+1)=>decide (m+1=(p i).val))=upper p := by
    funext i; apply Bool.eq_iff_iff.mpr; simp only [upper,decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]; exact eq_comm
  have a : Path (program D P) x w (.inl .low) (Sizing.pack ls b) 1
      (.inl (.high (lower p))) (Sizing.pack ls b) := by
    apply one
    change ((.inl (.high (fun i => decide (0=(p i).val))) : Mode (d+1) A Q ⊕ Bool),store (Sizing.pack ls b) (.inl .zero)
      ⟨b.mem (ls .zero),.stay,(.inl (.high (fun i => decide (0=(p i).val))) : Mode (d+1) A Q ⊕ Bool)⟩)=_
    rw [stay,lo]
  have c : Path (program D P) x w (.inl (.high (lower p))) (Sizing.pack ls b) 1
      (.inl (.input (lower p) (upper p))) (Sizing.pack ls b) := by
    apply one
    change ((.inl (.input (lower p) (fun i => decide (m+1=(p i).val))) : Mode (d+1) A Q ⊕ Bool),store (Sizing.pack ls b) (.inl .limit)
      ⟨b.mem (ls .limit),.stay,(.inl (.input (lower p) (fun i => decide (m+1=(p i).val))) : Mode (d+1) A Q ⊕ Bool)⟩)=_
    rw [stay,hi]
  have e : Path (program D P) x w (.inl (.input (lower p) (upper p))) (Sizing.pack ls b) 1
      (.inl (.write (upper p) (entry D x w p))) (Sizing.pack ls b) := by
    apply one
    change ((.inl (.write (upper p) (square D (lower p) (upper p) (layout x w (p 0).val))) : Mode (d+1) A Q ⊕ Bool),store (Sizing.pack ls b) (.inl (.digit 0)) ⟨b.mem (ls (.digit 0)),.stay,
      (.inl (.write (upper p) (square D (lower p) (upper p) (layout x w (p 0).val))) : Mode (d+1) A Q ⊕ Bool)⟩)=_
    rw [stay]; exact congrArg (fun v=>(Sum.inl (Mode.write (upper p) v),Sizing.pack ls b)) (entry_value D x w p)
  have f : Path (program D P) x w (.inl (.write (upper p) (entry D x w p)))
      (Sizing.pack ls b) 1 (.inl (.adjust (upper p) (Fin.last (d+1)))) _ :=
    one (congrArg (Prod.mk _) (address_store (m+1) addr (fun i=>(p i).val) b (entry D x w p)
      (.inl (.adjust (upper p) (Fin.last (d+1))) : Mode (d+1) A Q ⊕ Bool)))
  exact ((a.join c).join e).join f
end
end PhysicalPnp.ShellGridWriter
