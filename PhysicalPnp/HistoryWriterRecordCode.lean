import PhysicalPnp.HistoryWriterNested
import PhysicalPnp.HistoryWriterTuple

/-! A literal field is the sum of finitely many live cursor positions and
a fixed natural offset. Printing this many zero digits takes consecutive
runs; no arithmetic on the binary variable number is performed by the tape. -/
namespace PhysicalPnp.HistoryWriter.RecordCode

open Nested
open private frame from PhysicalPnp.HistoryCNF

def batch : List (Script R)→Script R | []=>.skip | p::ps=>.seq p (batch ps)
def text (w : Word) : Script R := batch (w.map Script.bit)

@[simp] theorem value_batch [DecidableEq R] (ps : List (Script R)) (x : Word) (a : R→ℕ) :
    (batch ps).value x a=ps.flatMap (fun p=>p.value x a) := by
  induction ps <;> simp_all [batch,Script.value]

@[simp] theorem safe_batch (ps : List (Script R)) : (batch ps).Safe ↔ ∀p∈ps,p.Safe := by
  induction ps <;> simp_all [batch,Script.Safe]

@[simp] theorem changes_batch (ps : List (Script R)) (r : R) :
    (batch ps).changes r ↔ ∃p∈ps,p.changes r := by
  induction ps <;> simp_all [batch,Script.changes]

@[simp] theorem value_text [DecidableEq R] (w x : Word) (a : R→ℕ) : (text w).value x a=w := by
  simp [text,Script.value,List.flatMap_map,Function.comp_def]

@[simp] theorem safe_text (w : Word) : (text (R:=R) w).Safe := by
  rw [text,safe_batch]; intro p hp; obtain ⟨b,_,rfl⟩:=List.mem_map.mp hp; trivial
@[simp] theorem changes_text (w : Word) (r : R) : ¬(text w).changes r := by
  rw [text,changes_batch]; rintro ⟨p,hp,h⟩; obtain ⟨b,_,rfl⟩:=List.mem_map.mp hp; exact h

theorem fold_ofFn (f : ℕ→Word) (i n : ℕ) : fold f i n=(List.ofFn (fun j : Fin n=>f (i+j.val))).flatten := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>rw [List.ofFn_succ]; simp [fold,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def tokens (w : Word) := w.flatMap (fun b=>[true,b])

private theorem digits (w : Word) : BinarySATRaw.digitsCode w=tokens w++[false] := by
  induction w with
  | nil=>rfl
  | cons b w ih=>
    change true::b::BinarySATRaw.digitsCode w=_
    simp [tokens,ih,List.append_assoc]

def blank (n : ℕ) := tokens (List.replicate n false)

@[simp] theorem blank_add (u v : ℕ) : blank (u+v)=blank u++blank v := by
  unfold blank tokens
  rw [List.replicate_add,List.flatMap_append]

private theorem repeat_blank (j n : ℕ) : fold (fun _=>[true,false]) j n=blank n := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>simp [fold,ih,blank,tokens,List.replicate_succ]

structure Field (R : Type) where
  cursors : List R
  offset : ℕ

def Field.total (f : Field R) (a : R→ℕ) := (f.cursors.map a).sum+f.offset

def Field.program (f : Field R) : Script (Option R) :=
  .seq (batch (f.cursors.map fun r=>.loop none (some r) (text [true,false])))
    (text (blank f.offset++[true,true]))

private theorem cursor_digits [DecidableEq R] (rs : List R) (x : Word) (a : Option R→ℕ) :
    (batch (rs.map fun r=>.loop none (some r) (text [true,false]))).value x a=
      blank ((rs.map (fun r=>a (some r))).sum) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change fold (fun j=>(text [true,false]).value x (Function.update a none j)) 0 _ ++ _=_
    simp only [value_text,repeat_blank]
    rw [ih]; simp [blank_add]

@[simp] theorem field_value [DecidableEq R] (f : Field R) (x : Word) (a : Option R→ℕ) :
    f.program.value x a=blank (f.total (fun r=>a (some r)))++[true,true] := by
  simp only [Field.program,Script.value,cursor_digits,value_text,Field.total,blank_add,List.append_assoc]

@[simp] theorem field_safe (f : Field R) : f.program.Safe := by
  simp [Field.program,Script.Safe]

@[simp] theorem field_quiet (f : Field R) (r : R) : ¬f.program.changes (some r) := by
  simp [Field.program,Script.changes]

structure Literal (R : Type) where
  fields : List (Field R)
  sign : Bool

def spelling (fs : List (Field R)) (a : R→ℕ) := fs.foldr (fun u w=>Tuple.field (u.total a) w) []

def Literal.raw (l : Literal R) (a : R→ℕ) : BinarySATRaw.Literal := (spelling l.fields a,l.sign)

def Literal.program (l : Literal R) : Script (Option R) :=
  batch [text [true,l.sign],batch (l.fields.map Field.program),text [false]]

private theorem field_list [DecidableEq R] (fs : List (Field R)) (x : Word) (a : Option R→ℕ) :
    (batch (fs.map Field.program)).value x a=tokens (spelling fs (fun r=>a (some r))) := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    change f.program.value x a ++ (batch (fs.map Field.program)).value x a = _
    rw [field_value,ih]
    simp [spelling,Tuple.field,blank,tokens,List.append_assoc]

theorem literal_value [DecidableEq R] (l : Literal R) (x : Word) (a : Option R→ℕ) :
    l.program.value x a=true::BinarySATRaw.literalCode (l.raw (fun r=>a (some r))) := by
  change (text [true,l.sign]).value x a ++ ((batch (l.fields.map Field.program)).value x a ++
    ((text [false]).value x a ++ []))=_
  simp only [value_text,field_list,List.append_nil,List.cons_append,List.nil_append,
    Literal.raw,BinarySATRaw.literalCode,digits]

@[simp] theorem literal_safe (l : Literal R) : l.program.Safe := by simp [Literal.program]
@[simp] theorem literal_quiet (l : Literal R) (r : R) : ¬l.program.changes (some r) := by simp [Literal.program]

def row (ls : List (Literal R)) : Script (Option R) :=
  batch [text [true],batch (ls.map Literal.program),text [false]]

private theorem literals_value [DecidableEq R] (ls : List (Literal R)) (x : Word) (a : Option R→ℕ) :
    (batch (ls.map Literal.program)).value x a++[false] =
      BinarySATRaw.clauseCode (ls.map (fun l=>l.raw (fun r=>a (some r)))) := by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>
    change (l.program.value x a ++ (batch (ls.map Literal.program)).value x a)++[false]=
      true :: (BinarySATRaw.literalCode _ ++ BinarySATRaw.clauseCode _)
    rw [List.append_assoc,ih,literal_value]; rfl

@[simp] theorem row_value [DecidableEq R] (ls : List (Literal R)) (x : Word) (a : Option R→ℕ) :
    (row ls).value x a=true::BinarySATRaw.clauseCode (ls.map (fun l=>l.raw (fun r=>a (some r)))) := by
  change (text [true]).value x a ++ ((batch (ls.map Literal.program)).value x a ++
    ((text [false]).value x a ++ []))=_
  simp only [value_text,List.append_nil,List.singleton_append,literals_value]

@[simp] theorem row_safe (ls : List (Literal R)) : (row ls).Safe := by simp [row]
@[simp] theorem row_quiet (ls : List (Literal R)) (r : R) : ¬(row ls).changes (some r) := by simp [row]

def fragment (F : BinarySATRaw.Formula) := F.flatMap (fun c=>true::BinarySATRaw.clauseCode c)

@[simp] theorem fragment_append (f g : BinarySATRaw.Formula) : fragment (f++g)=fragment f++fragment g := by
  simp [fragment]

theorem close (F : BinarySATRaw.Formula) : BinarySATRaw.code F=fragment F++[false] := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>
    change true::(BinarySATRaw.clauseCode c++BinarySATRaw.code cs)=_
    simp [fragment,ih,List.append_assoc]

end PhysicalPnp.HistoryWriter.RecordCode
