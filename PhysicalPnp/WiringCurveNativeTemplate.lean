import PhysicalPnp.WiringCurveNativeExec

/-! A finite template for a block of raw tokens. All name offsets are
tested against the same on-tape anchor. Both the final block and an
interior block can have several competing settings. The reader keeps
every matching setting until the boundary bit determines which is legal. -/
namespace PhysicalPnp.WiringCurve.Native.Template

open Lexer BinarySATRaw
open private frame from PhysicalPnp.HistoryCNF

inductive Token (A : Type) | bit (b : Bool) | name (a : A) deriving DecidableEq
structure Format (A P : Type) where
  body : List (Token A)
  address : (Bool×P)→A→Key
  stride : Offset

variable {A P : Type} [DecidableEq A] [Fintype P] [DecidableEq P]
abbrev Setting (P : Type) := Bool×P

def wanted (base : ℕ) (k : Key) : ℕ := (if k.1 then base else 0)+k.2.val

def emit (f : Format A P) (a : ℕ) (p : Setting P) : List (Token A)→Word
  | []=>[]
  | .bit b::xs=>b::emit f a p xs
  | .name n::xs=>digitsCode (wanted a (f.address p n)).bits++emit f a p xs

/-- Each block starts with the first clause, first literal and positive sign,
then the numeral of its unique address anchor. -/
def body (f : Format A P) (a : ℕ) (p : Setting P) := digitsCode a.bits++emit f a p f.body
def block (f : Format A P) (a : ℕ) (p : Setting P) := true::true::true::body f a p

inductive Sequence (f : Format A P) : ℕ→Word→Prop
  | last (a : ℕ) (p : P) : Sequence f a (block f a (true,p)++[false])
  | more {a : ℕ} (p : P) {tail} : Sequence f (a+f.stride.val) tail→Sequence f a (block f a (false,p)++tail)

def After (f : Format A P) (a : ℕ) (last : Bool) (xs : Word) : Prop :=
  if last then xs=[false] else Sequence f (a+f.stride.val) xs

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
private theorem seq_iff (f : Format A P) (a : ℕ) (x : Word) :
    Sequence f a x ↔ ∃p : Setting P,∃tail,After f a p.1 tail ∧ x=block f a p++tail := by
  constructor
  · rintro (⟨a,p⟩|⟨p,h⟩)
    · exact ⟨(true,p),[false],rfl,rfl⟩
    · exact ⟨(false,p),_,h,rfl⟩
  · rintro ⟨⟨b,p⟩,t,h,rfl⟩;cases b
    · exact .more p h
    · change t=[false] at h;subst t;exact .last _ _

abbrev Cursor (f : Format A P) := {l : List (Token A) // l∈f.body.tails}
instance (f : Format A P) : Fintype (Cursor f) := Fintype.ofFinset f.body.tails.toFinset (by intro l;exact List.mem_toFinset)

private theorem tail_mem {l : List α} {x : α} {xs : List α} (h : x::xs∈l.tails) : xs∈l.tails :=
  (List.mem_tails _ _).mpr ((List.suffix_cons x xs).trans ((List.mem_tails _ _).mp h))

inductive Phase (C H : Type)
  | start | second (later : Bool) | third (later : Bool) | anchor (later : Bool)
  | walk (cursor : C) (hypotheses : H) | finish (value : Bool) deriving Fintype

abbrev State (f : Format A P) := Phase (Cursor f) (Finset (Setting P))

private def shift (f : Format A P) (later : Bool) : Key := if later then (true,f.stride) else (false,0)
private def atBase (f : Format A P) (base : Word) (later : Bool) := wanted (num base) (shift f later)

private def head (f : Format A P) : Cursor f := ⟨f.body,(List.mem_tails _ _).mpr (List.suffix_refl _)⟩

def action (f : Format A P) : State f→Cmd (State f)
  | .start=>.bit (fun b=>if b then .second false else .finish false)
  | .second t=>.bit (fun b=>if b then .third t else .finish false)
  | .third t=>.bit (fun b=>if b then .anchor t else .finish false)
  | .anchor t=>.name true (fun test=>if test (shift f t) then .walk (head f) Finset.univ else .finish false)
  | .finish b=>.finish b
  | .walk ⟨[],_⟩ H=>.bit fun b=>if ∃p : P,(!b,p)∈H then (if b then .second true else .finish true) else .finish false
  | .walk ⟨.bit b::tail,h⟩ H=>.bit fun d=>if d=b then .walk ⟨tail,tail_mem h⟩ H else .finish false
  | .walk ⟨.name a::tail,h⟩ H=>.name false fun test=>.walk ⟨tail,tail_mem h⟩ (H.filter (fun p=>test (f.address p a)))

def parser (f : Format A P) : Parser (State f) := ⟨.start,action f⟩

private def remaining (f : Format A P) (a : ℕ) (s : List (Token A)) (H : Finset (Setting P)) (xs : Word) : Prop :=
  ∃p∈H,∃u,After f a p.1 u ∧ xs=emit f a p s++u

private def fromName (f : Format A P) (a : ℕ) (x : Word) : Prop :=
  ∃p : Setting P,∃u,After f a p.1 u ∧ x=body f a p++u

private def spec (f : Format A P) : State f→Word→Word→Prop
  | .start,_,x=>Sequence f 0 x
  | .second l,base,x=>∃tail,x=true::true::tail ∧ fromName f (atBase f base l) tail
  | .third l,base,x=>∃tail,x=true::tail ∧ fromName f (atBase f base l) tail
  | .anchor l,base,x=>fromName f (atBase f base l) x
  | .walk cur H,base,x=>remaining f (num base) cur.val H x
  | .finish b,_,x=>b=true ∧ x=[]

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
private theorem sequence_header (f : Format A P) (a : ℕ) (xs : Word) :
    Sequence f a xs ↔ ∃tail,xs=true::true::true::tail ∧ fromName f a tail := by
  rw [seq_iff];constructor
  · rintro ⟨p,u,h,rfl⟩;exact ⟨_,rfl,p,u,h,rfl⟩
  · rintro ⟨t,rfl,p,u,h,rfl⟩;exact ⟨p,u,h,rfl⟩

omit [DecidableEq A] [DecidableEq P] in
private theorem read_anchor (f : Format A P) (a : ℕ) (x : Word) :
    fromName f a x ↔ ∃ds t,takeName x=some (ds,t) ∧ Canonical ds ∧ num ds=a ∧ remaining f (num ds) f.body Finset.univ t := by
  constructor
  · rintro ⟨p,u,h,rfl⟩
    exact ⟨a.bits,emit f a p f.body++u,by simp [body,List.append_assoc],canonical_bits a,num_bits a,
      by rw [num_bits];exact ⟨p,Finset.mem_univ _,u,h,rfl⟩⟩
  · rintro ⟨ds,t,parse,can,ha,p,_,u,h,rest⟩
    rw [ha] at h rest
    refine ⟨p,u,h,?_⟩
    rw [name_split parse,rest,show ds=a.bits from can.trans (congrArg Nat.bits ha)];simp [body,List.append_assoc]

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
private theorem read_name (f : Format A P) (base : Word) (l : A) (s : List (Token A)) (H) (x : Word) :
    remaining f (num base) (.name l::s) H x ↔
    ∃ds t,takeName x=some (ds,t) ∧ Canonical ds ∧
      remaining f (num base) s (H.filter (fun p=>tests base ds (f.address p l))) t := by
  constructor
  · rintro ⟨p,mem,u,h,rfl⟩
    let w:=wanted (num base) (f.address p l)
    refine ⟨w.bits,_,by simp [emit,List.append_assoc,w],canonical_bits w,p,Finset.mem_filter.mpr ⟨mem,?_⟩,u,h,rfl⟩
    simp [tests,num_bits,w,wanted]
  · rintro ⟨ds,t,pr,can,p,mem,u,h,rfl⟩
    obtain ⟨m,ok⟩:=Finset.mem_filter.mp mem
    have eq:num ds=wanted (num base) (f.address p l):=of_decide_eq_true ok
    refine ⟨p,m,u,h,?_⟩
    rw [name_split pr,can.trans (congrArg Nat.bits eq)];simp [emit,List.append_assoc]

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
private theorem plain_bit (f : Format A P) (base : ℕ) (b : Bool) (s : List (Token A)) (H) (x : Word) :
    remaining f base (.bit b::s) H x ↔ ∃tail,x=b::tail ∧ remaining f base s H tail := by
  constructor
  · rintro ⟨p,m,u,h,rfl⟩;exact ⟨_,rfl,p,m,u,h,rfl⟩
  · rintro ⟨t,rfl,p,m,u,h,rfl⟩;exact ⟨p,m,u,h,rfl⟩

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
private theorem boundary (f : Format A P) (base : Word) (H) (x : Word) :
    remaining f (num base) [] H x ↔ ((∃p : P,(true,p)∈H) ∧ x=[false]) ∨
      ((∃p : P,(false,p)∈H) ∧ Sequence f (num base+f.stride.val) x) := by
  constructor
  · rintro ⟨⟨b,p⟩,m,t,h,rfl⟩;cases b
    · exact Or.inr ⟨⟨p,m⟩,h⟩
    · exact Or.inl ⟨⟨p,m⟩,h⟩
  · rintro (⟨⟨p,m⟩,h⟩|⟨⟨p,m⟩,h⟩)
    · exact ⟨(true,p),m,x,h,rfl⟩
    · exact ⟨(false,p),m,x,h,rfl⟩

private def Next (ok : Q→Word→Word→Prop) (base xs : Word) : Cmd Q→Prop
  | .finish b=>b=true ∧ xs=[]
  | .bit f=>∃d tail,xs=d::tail ∧ ok (f d) base tail
  | .name save f=>∃ds t,takeName xs=some (ds,t) ∧ Canonical ds ∧
    ok (f (tests base ds)) (if save then ds else base) t

omit [DecidableEq A] in
private theorem step_iff (f : Format A P) (q : State f) (base xs : Word) :
    spec f q base xs ↔ Next (spec f) base xs (action f q) := by
  cases q with
  | finish b=>rfl
  | start=>
    rw [show spec f .start base xs=Sequence f 0 xs from rfl,sequence_header]
    cases xs with
    | nil=>simp [action,Next]
    | cons d ds=>cases d <;> simp [action,Next,spec,atBase,shift,wanted]
  | second later=>
    cases xs with
    | nil=>simp [action,Next,spec]
    | cons d ds=>cases d <;> simp [action,Next,spec]
  | third later=>
    cases xs with
    | nil=>simp [action,Next,spec]
    | cons d ds=>cases d <;> simp [action,Next,spec]
  | anchor later=>
    change fromName _ _ _ ↔ _
    rw [read_anchor];simp only [action,Next,ite_true]
    apply exists_congr;intro ds;apply exists_congr;intro t
    by_cases hit:num ds=atBase f base later
    · have h:tests base ds (shift f later)=true:=decide_eq_true hit
      simp [h,hit,spec,head]
    · have h:tests base ds (shift f later)=false:=decide_eq_false hit
      simp [h,hit,spec]
  | walk cur H=>
    rcases cur with ⟨l,h⟩
    cases l with
    | nil=>
      change remaining _ _ [] _ _ ↔ _;rw [boundary]
      cases xs with
      | nil=>simp [action,Next,sequence_header]
      | cons d ds=>
        cases d <;> simp only [action,Next,List.cons.injEq,exists_and_left,exists_eq_left',Bool.not_true,Bool.not_false,
          sequence_header,Bool.false_eq_true,false_and,exists_false,true_and,exists_eq_left,reduceCtorEq]
        · by_cases found:∃p : P,(true,p)∈H <;> simp [found,spec,Next]
        · by_cases found:∃p : P,(false,p)∈H <;> simp [found,spec,Next,atBase,shift,wanted]
    | cons tok l=>
      cases tok with
      | bit b=>
        change remaining _ _ _ _ _ ↔ _;rw [plain_bit]
        cases xs with
        | nil=>simp [action,Next]
        | cons d ds=>by_cases eq:d=b <;> simp [action,Next,spec,eq]
      | name a=>change remaining _ _ _ _ _ ↔ _;rw [read_name];rfl

omit [DecidableEq A] in
private theorem eval_iff (f : Format A P) (n : ℕ) (q : State f) (base xs : Word)
    (enough : xs.length<n) : eval (parser f) n q base xs=true ↔ spec f q base xs := by
  induction n generalizing q base xs with
  | zero=>omega
  | succ n ih=>
    rw [step_iff];simp only [eval,parser]
    cases h:action f q with
    | finish b=>simp [Next]
    | bit g=>cases xs with
      | nil=>simp [Next]
      | cons d ds=>
        simpa [Next] using
          ih (g d) base ds (by simp at enough;omega)
    | name save g=>
      cases hn:takeName xs with
      | none=>simp [Next,hn]
      | some w=>rcases w with ⟨ds,t⟩
                have small:t.length<n:=by
                  have d:(digitsCode ds).length>0:=by cases ds <;> simp [digitsCode,frame]
                  rw [name_split hn,List.length_append] at enough;omega
                have rec:=ih (g (tests base ds)) (if save then ds else base) t small
                simpa [Next,hn,last_canonical] using and_congr_right (a:=Canonical ds) (fun _=>rec)

omit [DecidableEq A] in
/-- Complete recognition on arbitrary raw words by a single fixed finite
controller. The public field layout and stride do not change with the number
of blocks or the length of their numerical addresses. -/
theorem scan_iff (f : Format A P) (xs : Word) : scan (parser f) xs=true ↔ Sequence f 0 xs :=
  eval_iff f _ .start [] xs (by omega)

theorem native (f : Format A P) (xs : Word) :
    ((machine (parser f)).run ((machine (parser f)).initial xs []) (clock.eval xs.length)).control
      =.halt (scan (parser f) xs) := native_scan _ _

def stream (f : Format A P) (a : ℕ) : List P→Word
  | []=>[false]
  | p::ps=>block f a (ps.isEmpty,p)++stream f (a+f.stride.val) ps

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
theorem sequence_stream (f : Format A P) (a : ℕ) (x : Word) :
    Sequence f a x ↔ ∃ p ps,x=stream f a (p::ps) := by
  constructor
  · intro h;induction h with
    | last a p=>exact ⟨p,[],rfl⟩
    | more p _ ih=>obtain ⟨q,tail,rfl⟩:=ih;exact ⟨p,q::tail,rfl⟩
  · rintro ⟨p,ps,rfl⟩
    induction ps generalizing a p with
    | nil=>exact .last a p
    | cons q tail ih=>exact .more p (ih _ _)

omit [DecidableEq A] [Fintype P] [DecidableEq P] in
theorem stream_ofFn (f : Format A P) (a : ℕ) (p : Fin n→P) :
    stream f a (List.ofFn p)=((List.finRange n).flatMap
      (fun j=>block f (a+f.stride.val*j.val) (decide (j.val+1=n),p j)))++[false] := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    rw [List.ofFn_succ,stream,List.finRange_succ,List.flatMap_cons,List.flatMap_map,ih]
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,List.append_assoc]
    congr 1
    · have test : (List.ofFn (fun j=>p j.succ)).isEmpty=decide (0+1=n+1):=by
        cases n <;> simp [List.ofFn_succ]
      rw [test]
    · congr 1;apply List.flatMap_congr;intro j _
      simp [Function.comp_def,Nat.mul_succ,add_assoc,add_comm,add_left_comm]

end PhysicalPnp.WiringCurve.Native.Template
