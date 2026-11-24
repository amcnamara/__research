import PhysicalPnp.HistoryWriterRecordCode
import PhysicalPnp.HistoryWriterStreamBounds

/-! A finite clause program emits ordinary signed records on the native
tape. Its loop limits are live registers, each clause may name those
registers, and a branch can inspect one original input cell. -/
namespace PhysicalPnp.HistoryWriter.RecordProgram

open Nested RecordCode Stream

inductive Form (R : Type) where
  | empty | clause (literals : List (Literal R)) | seq (p q : Form R)
  | loop (index limit : R) (body : Form R)
  | on (r : R) (test : Mark→(R→Bool)→Bool) (yes no : Form R)

def Form.program : Form R→Script (Option R)
  | .empty=>.skip | .clause ls=>row ls | .seq p q=>.seq p.program q.program
  | .loop i l p=>.loop (some i) (some l) p.program
  | .on r f p q=>.on (some r) (fun m bs=>f m (fun j=>bs (some j))) p.program q.program

def Form.changes : Form R→R→Prop
  | .empty,_ | .clause _,_=>False
  | .seq p q,r | .on _ _ p q,r=>p.changes r ∨ q.changes r
  | .loop i _ p,r=>r=i ∨ p.changes r

def Form.Safe : Form R→Prop
  | .empty | .clause _=>True
  | .seq p q | .on _ _ p q=>p.Safe ∧ q.Safe
  | .loop i l p=>i≠l ∧ ¬p.changes i ∧ p.Safe

def Form.raw [DecidableEq R] : Form R→Word→(R→ℕ)→BinarySATRaw.Formula
  | .empty,_,_=>[]
  | .clause ls,_,a=>[ls.map (fun l=>l.raw a)]
  | .seq p q,x,a=>p.raw x a++q.raw x a
  | .loop i l p,x,a=>(List.ofFn (fun j : Fin (a l)=>p.raw x (Function.update a i j.val))).flatten
  | .on r f p q,x,a=>if testAt x a r f then p.raw x a else q.raw x a

def many : List (Form R)→Form R | []=>.empty | p::ps=>.seq p (many ps)

@[simp] theorem raw_many [DecidableEq R] (ps : List (Form R)) (x : Word) (a : R→ℕ) :
    (many ps).raw x a=ps.flatMap (fun p=>p.raw x a) := by induction ps <;> simp_all [many,Form.raw]

@[simp] theorem safe_many (ps : List (Form R)) : (many ps).Safe ↔ ∀p∈ps,p.Safe := by
  induction ps <;> simp_all [many,Form.Safe]

@[simp] theorem changes_many (ps : List (Form R)) (r : R) :
    (many ps).changes r ↔ ∃p∈ps,p.changes r := by induction ps <;> simp_all [many,Form.changes]

theorem compiled_changes (p : Form R) (r : R) : p.program.changes (some r) ↔ p.changes r := by
  induction p <;> simp_all [Form.changes,Form.program,Script.changes]

theorem compiled_safe (p : Form R) (safe : p.Safe) : p.program.Safe := by
  induction p <;> simp_all [Form.program,Script.Safe,Form.Safe,compiled_changes]

private theorem project_update [DecidableEq R] (r : R) (a : Option R→ℕ) (j : ℕ) :
    (fun u=>Function.update a (some r) j (some u))=Function.update (fun u=>a (some u)) r j := by
  funext u; by_cases h:u=r <;> simp [h,Function.update_apply]

private theorem fragment_flat (f : Fin n→BinarySATRaw.Formula) :
    fragment (List.ofFn f).flatten=(List.ofFn (fun i=>fragment (f i))).flatten := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,fragment_append,ih]; rfl

theorem content [DecidableEq R] (p : Form R) (x : Word) (a : Option R→ℕ) :
    p.program.value x a=fragment (p.raw x (fun r=>a (some r))) := by
  induction p generalizing a with
  | empty=>rfl
  | clause ls=>simpa only [Form.program,Form.raw,fragment,List.flatMap_cons,List.flatMap_nil,List.append_nil] using row_value ls x a
  | seq p q ih jh=>simp only [Form.program,Script.value,ih,jh,Form.raw,fragment_append]
  | loop i l p ih=>simp only [Form.program,Script.value,fold_ofFn,Nat.zero_add,ih,project_update,Form.raw,fragment_flat]
  | on r f p q ih jh=>
    simp only [Form.program,Script.value,Form.raw,testAt]
    split <;> simp_all

/-- One finite board and one polynomial deadline handle all lengths. The
input alphabet, the output alphabet, and the tape code are those of
MachineReduction.Writes. -/
theorem writes [DecidableEq R] [Fintype R] (p : Form R) (safe : p.Safe)
    (settings : Bounds.Settings (Option R)) (upper : Polynomial ℕ) (a : Word→R→ℕ)
    (setup : ∀x, Bounds.install settings x.length (zero (Option R))=⟨Option.elim' 0 (a x),[]⟩)
    (bounded : ∀x r,a x r≤upper.eval x.length) (fresh : ∀x r,p.changes r→a x r=0) :
    MachineReduction.Writes (fun x=>BinarySATRaw.code (p.raw x (a x))) := by
  let script:=Script.seq p.program (text [false])
  apply Bounds.writes settings script.code script.start _ (script.cost.comp upper)
  intro x
  have hsafe : script.Safe := ⟨compiled_safe p safe,safe_text _⟩
  obtain ⟨u,hu,run⟩:=executes script hsafe x (Option.elim' 0 (a x)) (upper.eval x.length) (by
    rintro (_|r); exact Nat.zero_le _; exact bounded x r) (by
    rintro (_|r) h; rfl
    rcases h with h|h
    · exact fresh x r ((compiled_changes p r).mp h)
    · exact False.elim (changes_text _ _ h)) []
  rw [setup]
  refine ⟨u,by simpa [Polynomial.eval_comp] using hu,_,run,?_⟩
  simp only [script,Script.value,List.nil_append,content,value_text,close,Option.elim'_some]

end PhysicalPnp.HistoryWriter.RecordProgram
