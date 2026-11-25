import PhysicalPnp.RingTapeFields
import PhysicalPnp.RingTapeOrbitMath

/-! A fixed cursor program follows the next occurrence of a unary port
name. Its first scan seeks strictly later occurrences. If none exists it
uses the first occurrence in the tape. Both scans keep the outer record
and the previously emitted prefix intact. -/
namespace PhysicalPnp.RingTapeOrbit
open HistoryWriter HistoryWriter.Stream RingTape
open RingTapeOrbitMath (seek nextKey)

inductive Reg
  | outerCursor | outerKey | outerIndex | innerCursor | innerKey | innerIndex
  | zero | found | answer | count | scratch | group | phase
  deriving Fintype, DecidableEq

def outer : Fields Reg := ⟨.outerCursor,.outerKey,.outerIndex,by decide,by decide,by decide⟩
def inner : Fields Reg := ⟨.innerCursor,.innerKey,.innerIndex,by decide,by decide,by decide⟩

def less (i j : Reg) (yes no : Program Reg) := branch i (fun v=>v.right (some j)) yes no

@[simp] theorem less_run (i j : Reg) (yes no : Program Reg) (x : Word) (b : Bank Reg) :
    (less i j yes no).run x b=if b.reg i<b.reg j then yes.run x b else no.run x b := by
  simp [less,branch,view,at_]

def equal (i j : Reg) (yes no : Program Reg) := less i j no (less j i no yes)
theorem equal_run (i j : Reg) (yes no : Program Reg) (x : Word) (b : Bank Reg) :
    (equal i j yes no).run x b=if b.reg i=b.reg j then yes.run x b else no.run x b := by
  rcases Nat.lt_trichotomy (b.reg i) (b.reg j) with h|h|h
  · simp [equal,less_run,h,Nat.ne_of_lt h]
  · simp [equal,less_run,h]
  · simp [equal,less_run,h,Nat.not_lt_of_ge h.le,Nat.ne_of_gt h]

@[simp] theorem inner_bind (b : Bank Reg) (p k i : ℕ) (r : Reg) :
    (inner.bind b p k i).reg r=if r=.innerCursor then p else if r=.innerKey then k
      else if r=.innerIndex then i else b.reg r := by
  simp [Fields.bind,inner,Stream.set,Function.update_apply]

@[simp] theorem outer_bind (b : Bank Reg) (p k i : ℕ) (r : Reg) :
    (outer.bind b p k i).reg r=if r=.outerCursor then p else if r=.outerKey then k
      else if r=.outerIndex then i else b.reg r := by
  simp [Fields.bind,outer,Stream.set,Function.update_apply]

def takeMatch := seq (clone Reg.innerIndex .answer (by decide)) (inc .found)

def test (later : Bool) : Program Reg :=
  less .zero .found skip <| equal .innerKey .outerKey
    (if later then less .outerIndex .innerIndex takeMatch skip else takeMatch) skip

def scan (later : Bool) := inner.each (test later) (by cases later <;> decide)

def accept (later : Bool) (o k j a : ℕ) := if later then decide (o<j ∧ a=k) else decide (a=k)

def result (b : Bank Reg) : Option ℕ := if b.reg .found=0 then none else some (b.reg .answer)

private theorem test_run (later : Bool) (x : Word) (b : Bank Reg) (o k j a : ℕ)
    (z : b.reg .zero=0) (outerI : b.reg .outerIndex=o) (outerK : b.reg .outerKey=k)
    (innerI : b.reg .innerIndex=j) (innerK : b.reg .innerKey=a) (bound : j≤x.length) :
    (test later).run x b =
      if b.reg .found=0 ∧ accept later o k j a=true
      then Stream.set (Stream.set b .answer j) .found 1 else b := by
  by_cases done_ : b.reg .found=0 <;> by_cases same : a=k <;> by_cases ahead : o<j <;>
    cases later <;>
    simp [test,less_run,equal_run,takeMatch,skip,seq,clone,inc,accept,z,outerI,outerK,innerI,innerK,
      done_,same,ahead,Nat.pos_of_ne_zero,Stream.set,Function.update_of_ne,Nat.min_eq_left bound]

theorem length_le_keys (ks : List ℕ) : ks.length≤(keys ks).length := by
  induction ks with
  | nil => simp [keys]
  | cons k ks ih =>
    change ks.length+1≤(unary k++keys ks).length
    simp only [List.length_append,unary,RingTapeSource.unary,List.length_replicate,List.length_singleton]
    omega

private theorem scan_walk (later : Bool) (x : Word) (ks : List ℕ) (p j o k : ℕ) (b : Bank Reg)
    (z : b.reg .zero=0) (oj : b.reg .outerIndex=o) (ok : b.reg .outerKey=k) (len : j+ks.length≤x.length) :
    let end_ := inner.walk (test later) x p j ks b
    result end_=(result b).orElse (fun _=>seek ks j (accept later o k)) ∧ end_.out=b.out := by
  induction ks generalizing p j b with
  | nil =>
    simp [Fields.walk,seek,result,Option.orElse]
    split <;> rfl
  | cons a ks ih =>
    let here := inner.bind b (p+a) a j
    let t := (test later).run x here
    have innerOut : here.out=b.out := rfl
    have one : t = if b.reg .found=0 ∧ accept later o k j a=true
        then Stream.set (Stream.set here .answer j) .found 1 else here := by
      simpa [t,here] using test_run later x here o k j a (by simpa [here] using z)
        (by simpa [here] using oj) (by simpa [here] using ok) (by simp [here]) (by simp [here])
        (by simp only [List.length_cons] at len;omega)
    have fixed (r : Reg) (z1 : r≠.answer) (z2 : r≠.found) : t.reg r=here.reg r := by
      rw [one];split <;> simp [Stream.set,Function.update_of_ne,z1,z2]
    have rest := ih (p+a+1) (j+1) t (by simpa [fixed .zero (by decide) (by decide),here] using z)
      (by simpa [fixed .outerIndex (by decide) (by decide),here] using oj)
      (by simpa [fixed .outerKey (by decide) (by decide),here] using ok)
      (by simp only [List.length_cons] at len;omega)
    change result (inner.walk _ x (p+a+1) (j+1) ks t)=_ ∧ (inner.walk _ x (p+a+1) (j+1) ks t).out=_
    rw [rest.1,rest.2,one]
    cases hit : accept later o k j a <;> by_cases done_ : b.reg .found=0 <;>
      simp [result,here,seek,hit,done_,Stream.set,Function.update_of_ne]

theorem scan_value (later : Bool) (ks : List ℕ) (b : Bank Reg) (z : b.reg .zero=0) :
    let t := (scan later).run (keys ks) b
    result t=(result b).orElse (fun _=>seek ks 0 (accept later (b.reg .outerIndex) (b.reg .outerKey))) ∧
      t.out=b.out := by
  unfold scan
  rw [inner.each_keys _ _ (by cases later <;> decide)]
  exact scan_walk later _ ks 0 0 _ _ b z rfl rfl (by simpa using length_le_keys ks)

/-- A prior hit is kept on the second scan. Both passes run within the
same polynomial even when the target is absent. -/
def finish : Program Reg := less .zero .found skip (clear .answer)

def lookup : Program Reg := seq (clear .zero) <| seq (clear .found) <|
  seq (scan true) (seq (scan false) finish)

theorem lookup_value (ks : List ℕ) (b : Bank Reg) :
    let last := lookup.run (keys ks) b
    last.reg .answer=nextKey ks (b.reg .outerIndex) (b.reg .outerKey) ∧ last.out=b.out := by
  let x := keys ks
  let a := Stream.set (Stream.set b .zero 0) .found 0
  let first := (scan true).run x a
  let last := (scan false).run x first
  have ka (r : Reg) (z1 : r≠.zero) (z2 : r≠.found) : a.reg r=b.reg r := by
    simp [a,Stream.set,Function.update_of_ne,z1,z2]
  have kf (r : Reg) (h : r∉(scan true).changed) : first.reg r=a.reg r := (scan true).keeps x a r h
  have zeroA : a.reg .zero=0 := by simp [a,Stream.set,Function.update_of_ne]
  have one := scan_value true ks a zeroA
  have two := scan_value false ks first (by rw [kf _ (by decide)];exact zeroA)
  change result first=_ ∧ first.out=a.out at one
  change result last=_ ∧ last.out=first.out at two
  have emptyA : result a=none := by simp [result,a,Stream.set,Function.update_of_ne]
  rw [emptyA] at one
  rw [one.1,kf _ (by decide),kf _ (by decide),ka _ (by decide) (by decide),
    ka _ (by decide) (by decide)] at two
  have target : (result last).getD 0=nextKey ks (b.reg .outerIndex) (b.reg .outerKey) :=
    congrArg (fun v : Option ℕ=>v.getD 0) two.1
  have zeroL : last.reg .zero=0 :=
    ((scan false).keeps x first _ (by decide)).trans ((kf _ (by decide)).trans zeroA)
  change (finish.run x last).reg .answer=_ ∧ (finish.run x last).out=b.out
  rw [←target]
  by_cases h : last.reg .found=0 <;>
    simp [finish,less_run,zeroL,h,Nat.pos_of_ne_zero,clear,skip,result,Stream.set,two.2,one.2,a]

end PhysicalPnp.RingTapeOrbit
