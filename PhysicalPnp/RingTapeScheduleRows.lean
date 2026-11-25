import PhysicalPnp.RingTapeFields
import PhysicalPnp.SharingCircle

/-! Finite control groups consecutive unary fields into triples. The client
receives the three magnitudes as separate bounded cursors, even when names
are zero or a row repeats a name. -/
namespace PhysicalPnp.RingTapeSchedule
open RingTape HistoryWriter HistoryWriter.Stream
open SharingCircle (Triple)

inductive Slot | cursor | key | ordinal | zero | vNext | zNext | u | v | z deriving Fintype,DecidableEq,BEq
inductive Work | target | count | rail | copy | inverse | after_ | scratch deriving Fintype,DecidableEq,BEq
abbrev R := Slot ⊕ Work
instance : LawfulBEq R where
  eq_of_beq := by decide
  rfl := by decide
def s (i : Slot) : R := .inl i
def w (i : Work) : R := .inr i

def fields : Fields R := ⟨s .cursor,s .key,s .ordinal,by decide,by decide,by decide⟩
def lt (a b : R) (y n : Program R) := branch a (fun v=>v.right (some b)) y n

@[simp] theorem lt_run (a b : R) (y n : Program R) (x : Word) (reg : Bank R) :
    (lt a b y n).run x reg=if reg.reg a<reg.reg b then y.run x reg else n.run x reg := by
  simp [lt,branch,view,at_]

@[simp] theorem at_set (reg : Bank R) (i j : R) (k : ℕ) :
    (Stream.set reg i k).reg j=if j=i then k else reg.reg j := by
  simp [Stream.set,Function.update_apply]

@[simp] theorem out_set (reg : Bank R) (i : R) (k : ℕ) : (Stream.set reg i k).out=reg.out := rfl

structure Visible where
  ext : Work→ℕ
  out : Word

def visible (reg : Bank R) : Visible := ⟨fun i=>reg.reg (w i),reg.out⟩
@[simp] theorem visible_set (reg : Bank R) (i : Slot) (z : ℕ) :
    visible (Stream.set reg (s i) z)=visible reg := by
  unfold visible
  congr 1

@[simp] theorem visible_bind (b : Bank R) (p k i : ℕ) : visible (fields.bind b p k i)=visible b := by
  simp [Fields.bind,fields]

@[simp] theorem reg_bind (b : Bank R) (p k i : ℕ) (j : R) :
    (fields.bind b p k i).reg j=if j=s .cursor then p else if j=s .key then k else if j=s .ordinal then i else b.reg j := by
  simp [Fields.bind,fields]

def pushU := seq (clone (s .key) (s .u) (by decide)) (inc (s .vNext))
def pushV := seq (clone (s .key) (s .v) (by decide)) (seq (clear (s .vNext)) (inc (s .zNext)))
def finish (work : Program R) := seq (clone (s .key) (s .z) (by decide)) (seq work (clear (s .zNext)))
def visit (work : Program R) := lt (s .zero) (s .zNext) (finish work)
  (lt (s .zero) (s .vNext) pushV pushU)

def Quiet (work : Program R) := ∀i:Slot,s i∉work.changed

private theorem cursor_safe (work : Program R) (h : Quiet work) : fields.cursor∉(visit work).changed := by
  have a:=h .cursor
  simpa [fields,visit,lt,finish,pushU,pushV,branch,seq,clone,clear,inc,s] using a
private theorem ordinal_safe (work : Program R) (h : Quiet work) : fields.ordinal∉(visit work).changed := by
  have a:=h .ordinal
  simpa [fields,visit,lt,finish,pushU,pushV,branch,seq,clone,clear,inc,s] using a

def eachRow (work : Program R) (h : Quiet work) : Program R :=
  seq (clear (s .zero)) <| seq (clear (s .vNext)) <| seq (clear (s .zNext)) <|
    fields.each (visit work) (cursor_safe work h)

def tripleKeys (rs : List (Triple ℕ)) := rs.flatMap Triple.sites
def bytes (rs : List (Triple ℕ)) := keys (tripleKeys rs)

def Bounded (L : ℕ) (r : Triple ℕ) := r.a≤L ∧ r.b≤L ∧ r.c≤L

private theorem room (ls : List ℕ) {k : ℕ} (h:k∈ls) : k≤(keys ls).length := by
  induction ls with
  | nil=>simp at h
  | cons v vs ih=>
    rcases List.mem_cons.mp h with h|h
    · subst v;simp [keys,unary,RingTapeSource.unary]
    · have q:=ih h
      change k≤(unary v++keys vs).length
      rw [List.length_append];omega

theorem row_bound (rs : List (Triple ℕ)) (r : Triple ℕ) (h:r∈rs) : Bounded (bytes rs).length r := by
  have mem (k : ℕ) (hk:k∈r.sites) : k∈tripleKeys rs:=List.mem_flatMap.mpr ⟨r,h,hk⟩
  exact ⟨room _ (mem _ (by simp [Triple.sites])),room _ (mem _ (by simp [Triple.sites])),
    room _ (mem _ (by simp [Triple.sites]))⟩

def Reads (work : Program R) (x : Word) (f : Visible→Triple ℕ→Visible) :=
  ∀ (b : Bank R) (r : Triple ℕ), Bounded x.length r →
    b.reg (s .u)=r.a → b.reg (s .v)=r.b → b.reg (s .z)=r.c →
    visible (work.run x b)=f (visible b) r

private theorem rows_walk (work : Program R) (quiet : Quiet work) (x : Word)
    (f : Visible→Triple ℕ→Visible) (read : Reads work x f)
    (rs : List (Triple ℕ)) (bound : ∀r∈rs,Bounded x.length r) (p i : ℕ) (b : Bank R)
    (zero:b.reg (s .zero)=0) (v0:b.reg (s .vNext)=0) (z0:b.reg (s .zNext)=0) :
    visible (fields.walk (visit work) x p i (tripleKeys rs) b)=rs.foldl f (visible b) := by
  induction rs generalizing p i b with
  | nil=>simp [tripleKeys,Fields.walk]
  | cons r rs ih=>
    obtain ⟨ha,hb,hc⟩:=bound r (by simp)
    let bu:=fields.bind b (p+r.a) r.a i
    let A:=Stream.set (Stream.set bu (s .u) r.a) (s .vNext) 1
    let bv:=fields.bind A (p+r.a+1+r.b) r.b (i+1)
    let B:=Stream.set (Stream.set (Stream.set bv (s .v) r.b) (s .vNext) 0) (s .zNext) 1
    let bz:=fields.bind B (p+r.a+1+r.b+1+r.c) r.c (i+1+1)
    let C:=Stream.set bz (s .z) r.c
    let D:=Stream.set (work.run x C) (s .zNext) 0
    simp only [s] at zero v0 z0
    have one : (visit work).run x bu=A := by
      simp [visit,bu,lt_run,zero,v0,z0,pushU,seq,clone,inc,A,s,min_eq_left ha,Fields.bind,fields,
        Stream.set,Function.update_of_ne]
    have two : (visit work).run x bv=B := by
      simp [visit,bv,A,bu,lt_run,zero,v0,z0,pushV,seq,clone,inc,clear,B,s,min_eq_left hb,Fields.bind,fields,
        Stream.set,Function.update_of_ne]
    have three : (visit work).run x bz=D := by
      simp [visit,bz,B,bv,A,bu,lt_run,zero,v0,z0,finish,seq,clone,clear,C,D,s,min_eq_left hc,Fields.bind,fields,
        Stream.set,Function.update_of_ne]
    have c_read (j : Slot) : (work.run x C).reg (s j)=C.reg (s j) := work.keeps _ _ _ (quiet j)
    have obs : visible D=f (visible b) r := by
      rw [show visible D=visible (work.run x C) from visible_set ..,read C r ⟨ha,hb,hc⟩]
      · simp [C,bz,B,bv,A,bu]
      all_goals simp [C,bz,B,bv,A,bu,s]
    have start (j : Slot) (oj:j=.zero ∨ j=.vNext ∨ j=.zNext) : D.reg (s j)=0 := by
      rcases oj with rfl|rfl|rfl
      all_goals simp only [D,at_set]
      all_goals first | rfl | (simp only [c_read];simp [C,bz,B,bv,A,bu,s,zero])
    have tail:=ih (fun r hr=>bound r (by simp [hr])) (p+r.a+1+r.b+1+r.c+1) (i+1+1+1) D
      (start _ (by simp)) (start _ (by simp)) (start _ (by simp))
    simp only [tripleKeys,List.flatMap_cons,Triple.sites,List.cons_append,List.nil_append,Fields.walk,List.foldl_cons]
    rw [show fields.bind b (p+r.a) r.a i=bu from rfl,one]
    rw [show fields.bind A (p+r.a+1+r.b) r.b (i+1)=bv from rfl,two]
    rw [show fields.bind B (p+r.a+1+r.b+1+r.c) r.c (i+1+1)=bz from rfl,three]
    simpa only [tripleKeys,obs] using tail

theorem eachRow_value (work : Program R) (quiet : Quiet work) (rs : List (Triple ℕ))
    (f : Visible→Triple ℕ→Visible) (read : Reads work (bytes rs) f) (b : Bank R) :
    visible ((eachRow work quiet).run (bytes rs) b)=rs.foldl f (visible b) := by
  let a:=Stream.set (Stream.set (Stream.set b (s .zero) 0) (s .vNext) 0) (s .zNext) 0
  change visible ((fields.each (visit work) (cursor_safe work quiet)).run (keys (tripleKeys rs)) a)=_
  rw [Fields.each_keys _ _ _ (ordinal_safe work quiet)]
  have h:=rows_walk work quiet (bytes rs) f read rs (row_bound rs) 0 0 a
    (by simp [a,s]) (by simp [a,s]) (by simp [a,s])
  simpa only [bytes,a,visible_set] using h

end PhysicalPnp.RingTapeSchedule
