import PhysicalPnp.TotalWitnessBit
import PhysicalPnp.HistoryWriterNative

/-! Conditional execution at the level of ordinary CNF records. The shared
guard uses name zero. Prepending a one to each old little-endian name sends
its value to an odd positive address, including old name zero. -/
namespace PhysicalPnp.TotalWitnessBit.Guard

open HistoryWriter HistoryWriter.RecordProgram HistoryWriter.RecordCode
open Std.Sat (CNF)

def clause (b : Bool) (ls : List BinarySATRaw.Literal) : List BinarySATRaw.Literal :=
  ([],!b)::ls.map (fun l=>(true::l.1,l.2))

def guarded (b : Bool) (rows : BinarySATRaw.Formula) := rows.map (clause b)

def old (a : ℕ→Bool) (i : ℕ) := a (2*i+1)

def extend (b : Bool) (v : ℕ→Bool) (i : ℕ) := if i=0 then b else v (i/2)

@[simp] theorem extend_zero (b : Bool) (v : ℕ→Bool) : extend b v 0=b := by simp [extend]
@[simp] theorem old_extend (b : Bool) (v : ℕ→Bool) : old (extend b v)=v := by
  funext i; simp [old,extend,Nat.mul_comm]; congr 1; omega

private theorem old_clause (ls : List BinarySATRaw.Literal) (a : ℕ→Bool) :
    CNF.Clause.eval a ((ls.map (fun l=>(true::l.1,l.2))).map BinarySATRaw.value)=
      CNF.Clause.eval (old a) (ls.map BinarySATRaw.value) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,CNF.Clause.eval_cons,ih]
    rfl

theorem evaluates (rows : BinarySATRaw.Formula) (b : Bool) (a : ℕ→Bool) :
    (BinarySATRaw.meaning (guarded b rows)).eval a=
      (if a 0=b then (BinarySATRaw.meaning rows).eval (old a) else true) := by
  induction rows with
  | nil => simp [guarded,BinarySATRaw.meaning]
  | cons c cs ih =>
    change ((BinarySATRaw.meaning [clause b c]).head!.eval a && (BinarySATRaw.meaning (guarded b cs)).eval a)=_
    rw [ih]
    simp only [BinarySATRaw.meaning,List.map_cons,List.map_nil,List.head!_cons,CNF.eval_cons,
      clause,CNF.Clause.eval_cons,old_clause]
    change ((a 0 == !b || _) && _) = _
    cases h:a 0 <;> cases b <;> simp [h]

/-- Restrict all models to the requested branch. The other history can reuse
the same addresses since all of its clauses already have a true guard. -/
theorem select (rows : Bool→BinarySATRaw.Formula) (a : ℕ→Bool) :
    (BinarySATRaw.meaning (guarded true (rows true)++guarded false (rows false))).eval a =
      (BinarySATRaw.meaning (rows (a 0))).eval (old a) := by
  have append (u v : BinarySATRaw.Formula) :
      (BinarySATRaw.meaning (u++v)).eval a =
        ((BinarySATRaw.meaning u).eval a && (BinarySATRaw.meaning v).eval a) := by
    simp [BinarySATRaw.meaning,CNF.eval]
  rw [append,evaluates,evaluates]
  cases h:a 0 <;> simp

private def bumped (b : Bool) (l : Literal R) : Literal (Bool×R) :=
  ⟨⟨[],0⟩::l.fields.map (fun f=>⟨f.cursors.map (Prod.mk b),f.offset⟩),l.sign⟩

private theorem rename_fields (b : Bool) (fs : List (RecordCode.Field R)) (a : Bool×R→ℕ) :
    spelling (fs.map (fun f=>⟨f.cursors.map (Prod.mk b),f.offset⟩)) a =
      spelling fs (fun i=>a (b,i)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change Tuple.field _ (spelling _ _) = Tuple.field _ (spelling _ _)
    rw [ih]
    simp [Field.total, List.map_map,Function.comp_def]

private theorem bumped_raw (b : Bool) (l : Literal R) (a : Bool×R→ℕ) :
    (bumped b l).raw a = (true::(l.raw (fun i=>a (b,i))).1,l.sign) := by
  have eq:=rename_fields b l.fields a
  change (true::spelling _ a,l.sign)=_
  rw [eq]; rfl

/-- Translate an existing finite clause emitter. The two copies use separate
loop registers, so witness lengths and time limits may be different. -/
def mount (b : Bool) : Form R→Form (Bool×R)
  | .empty => .empty
  | .clause ls => .clause (⟨[],!b⟩::ls.map (bumped b))
  | .seq p q => .seq (mount b p) (mount b q)
  | .loop i lim p => .loop (b,i) (b,lim) (mount b p)
  | .on r f p q => .on (b,r) (fun m v=>f m (fun i=>v (b,i))) (mount b p) (mount b q)

theorem changes (b : Bool) (p : Form R) (s : Bool) (r : R) :
    (mount b p).changes (s,r) ↔ s=b ∧ p.changes r := by
  induction p <;> simp_all [mount,Form.changes,Prod.mk.injEq] <;> tauto

theorem safe (b : Bool) (p : Form R) (h : p.Safe) : (mount b p).Safe := by
  induction p <;> simp_all [mount,Form.Safe,changes]

theorem raw [DecidableEq R] (b : Bool) (p : Form R) (x : Word) (a : Bool×R→ℕ) :
    (mount b p).raw x a=guarded b (p.raw x (fun i=>a (b,i))) := by
  induction p generalizing a with
  | empty => rfl
  | clause ls =>
    simp only [mount,Form.raw,guarded,clause,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,bumped_raw]
    rfl
  | seq p q ih jh => simp [mount,Form.raw,ih,jh,guarded]
  | on r f p q ih jh =>
    simp only [mount,Form.raw,Nested.testAt,ih,jh]
    split <;> rfl
  | loop i lim p ih =>
    have update (j : ℕ) : (fun r=>Function.update a (b,i) j (b,r)) =
        Function.update (fun r=>a (b,r)) i j := by funext r; simp [Function.update_apply]
    simp only [mount,Form.raw,guarded,List.map_flatten,List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext j
    simpa only [Function.comp_apply,update,guarded] using ih (Function.update a (b,i) j.val)

end PhysicalPnp.TotalWitnessBit.Guard
