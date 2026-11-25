import PhysicalPnp.RingTapeCursors
import PhysicalPnp.RingTapeSourceRanks

/-! Iterate a native program over a table of unary fields. On each field it
sees the numeric value, ordinal, and delimiter position. The input tape
remains available to nested scans. Adjacent zeros encode distinct zeros. -/
namespace PhysicalPnp.RingTape
open HistoryWriter.Stream

abbrev unary := RingTapeSource.unary
def keys (xs : List ℕ) : Word := xs.flatMap unary

structure Fields (R : Type) where
  cursor : R
  key : R
  ordinal : R
  ck : cursor≠key
  co : cursor≠ordinal
  ko : key≠ordinal

namespace Fields
variable {R : Type} [DecidableEq R]

def bind (d : Fields R) (b : Bank R) (p k i : ℕ) : Bank R :=
  HistoryWriter.Stream.set (HistoryWriter.Stream.set (HistoryWriter.Stream.set b d.ordinal i) d.key k) d.cursor p

@[simp] theorem cursor_at (d : Fields R) (b : Bank R) (p k i : ℕ) : (d.bind b p k i).reg d.cursor=p := by
  simp [bind,HistoryWriter.Stream.set]
@[simp] theorem key_at (d : Fields R) (b : Bank R) (p k i : ℕ) : (d.bind b p k i).reg d.key=k := by
  simp [bind,HistoryWriter.Stream.set,Function.update_of_ne d.ck.symm]
@[simp] theorem ordinal_at (d : Fields R) (b : Bank R) (p k i : ℕ) : (d.bind b p k i).reg d.ordinal=i := by
  simp [bind,HistoryWriter.Stream.set,Function.update_of_ne d.co.symm,Function.update_of_ne d.ko.symm]
@[simp] theorem out_at (d : Fields R) (b : Bank R) (p k i : ℕ) : (d.bind b p k i).out=b.out := rfl

theorem away (d : Fields R) (b : Bank R) (p k i : ℕ) (z : R)
    (c : z≠d.cursor) (h : z≠d.key) (o : z≠d.ordinal) : (d.bind b p k i).reg z=b.reg z := by
  simp [bind,HistoryWriter.Stream.set,Function.update_of_ne c,Function.update_of_ne h,Function.update_of_ne o]

theorem absorb (d : Fields R) (b : Bank R) (p k i q l j : ℕ) :
    d.bind (d.bind b p k i) q l j=d.bind b q l j := by
  apply bank_eq
  swap
  · rfl
  intro z
  by_cases c : z=d.cursor
  · simp [c]
  by_cases h : z=d.key
  · simp [h]
  by_cases o : z=d.ordinal
  · simp [o]
  simp only [away _ _ _ _ _ _ c h o]

def action (d : Fields R) (body : Program R) : Program R :=
  branch d.cursor (fun v => v.raw==.bit true) (inc d.key)
    (seq body (seq (clear d.key) (inc d.ordinal)))

def each (d : Fields R) (body : Program R) (safe : d.cursor∉body.changed) : Program R :=
  seq (clear d.ordinal) (seq (clear d.key) (forInput d.cursor (d.action body)
    (by simp [action,branch,seq,inc,clear,safe,d.ck,d.co])))

private def tick (d : Fields R) (body : Program R) (w : Word) (b : Bank R) :=
  let s := (d.action body).run w b
  HistoryWriter.Stream.set s d.cursor (s.reg d.cursor+1)

private theorem on_true (d : Fields R) (body : Program R) (w : Word) (b : Bank R) (p k i : ℕ)
    (raw : layout w [] p=.bit true) :
    tick d body w (d.bind b p k i)=d.bind b (p+1) (k+1) i := by
  have h : (view w (d.bind b p k i) d.cursor).raw = .bit true := by simpa only [view,cursor_at] using raw
  simp only [tick,action,branch,h,beq_self_eq_true,if_true,inc]
  apply bank_eq
  swap
  · rfl
  intro z
  by_cases c : z=d.cursor
  · simp [c,HistoryWriter.Stream.set,Function.update_of_ne d.ck]
  by_cases e : z=d.key
  · simp [e,HistoryWriter.Stream.set,Function.update_of_ne d.ck.symm]
  by_cases o : z=d.ordinal
  · simp [o,HistoryWriter.Stream.set,Function.update_of_ne d.ko.symm,Function.update_of_ne d.co.symm]
  simp only [HistoryWriter.Stream.set,Function.update_of_ne c,Function.update_of_ne e,away _ _ _ _ _ _ c e o]

private theorem on_false (d : Fields R) (body : Program R) (w : Word) (b : Bank R) (p k i : ℕ)
    (safe : d.cursor∉body.changed) (number : d.ordinal∉body.changed) (raw : layout w [] p=.bit false) :
    tick d body w (d.bind b p k i)=d.bind (body.run w (d.bind b p k i)) (p+1) 0 (i+1) := by
  have h : (view w (d.bind b p k i) d.cursor).raw = .bit false := by simpa only [view,cursor_at] using raw
  have different : ((Mark.bit false)==(.bit true))=false := rfl
  simp only [tick,action,branch,h,different,Bool.false_eq_true,if_false,seq,clear,inc]
  apply bank_eq
  swap
  · rfl
  intro z
  by_cases c : z=d.cursor
  · simp [c,HistoryWriter.Stream.set,Function.update_of_ne d.ck,Function.update_of_ne d.co,body.keeps _ _ _ safe]
  by_cases e : z=d.key
  · simp [e,HistoryWriter.Stream.set,Function.update_of_ne d.ck.symm,Function.update_of_ne d.ko]
  by_cases o : z=d.ordinal
  · simp [o,HistoryWriter.Stream.set,Function.update_of_ne d.co.symm,Function.update_of_ne d.ko.symm,
      body.keeps _ _ _ number]
  simp only [HistoryWriter.Stream.set,Function.update_of_ne c,Function.update_of_ne e,
    Function.update_of_ne o,away _ _ _ _ _ _ c e o]

theorem raw_bit (w : Word) (p : ℕ) {v : Bool} (h : w[p]?=some v) : layout w [] p=.bit v := by
  obtain ⟨inside,val⟩ := List.getElem?_eq_some_iff.mp h
  have bound : p<(w.map Mark.bit).length := by simpa using inside
  simp [layout,List.getElem?_append_left bound,List.getElem?_append_left (show p<(w.map Mark.bit++[Mark.delimiter]).length by simp;omega),h]

/-- Logical visits to all completed records in order. Binding the three
dedicated cursors overwrites only those public fields of the incoming bank. -/
def walk (d : Fields R) (body : Program R) (w : Word) (p i : ℕ) : List ℕ → Bank R → Bank R
  | [],b => d.bind b p 0 i
  | k::ks,b => walk d body w (p+k+1) (i+1) ks (body.run w (d.bind b (p+k) k i))

private theorem field_run (d : Fields R) (body : Program R) (w : Word) (p h i : ℕ)
    (safe : d.cursor∉body.changed) (number : d.ordinal∉body.changed)
    (ones : ∀z<h,w[p+z]?=some true) (end_ : w[p+h]?=some false) (b : Bank R) (k rest : ℕ) :
    passes d.cursor ((d.action body).run w) (h+1+rest) (d.bind b p k i)=
      passes d.cursor ((d.action body).run w) rest
        (d.bind (body.run w (d.bind b (p+h) (k+h) i)) (p+h+1) 0 (i+1)) := by
  induction h generalizing p k with
  | zero =>
    rw [show 0+1+rest=rest+1 by omega,passes]
    change passes _ _ _ (tick d body w _)=_
    simp only [Nat.add_zero] at end_ ⊢
    rw [on_false d body w b p k i safe number (raw_bit _ _ end_)]
  | succ h ih =>
    rw [show (h+1)+1+rest=(h+1+rest)+1 by omega,passes]
    change passes _ _ _ (tick d body w _)=_
    have head := ones 0 (by omega)
    simp only [Nat.add_zero] at head
    rw [on_true _ _ _ _ _ _ _ (raw_bit _ _ head)]
    have tail := ih (p+1) (fun z hz => by simpa only [show p+1+z=p+(z+1) by omega] using ones (z+1) (by omega))
      (by simpa only [show p+1+h=p+(h+1) by omega] using end_) (k+1)
    simpa only [show p+1+h=p+(h+1) by omega,show k+1+h=k+(h+1) by omega] using tail

private theorem records (d : Fields R) (body : Program R) (safe : d.cursor∉body.changed)
    (number : d.ordinal∉body.changed) (pre : Word) (ks : List ℕ) (i : ℕ) (b : Bank R) :
    let w := pre++keys ks
    passes d.cursor ((d.action body).run w) (keys ks).length (d.bind b pre.length 0 i)=
      d.walk body w pre.length i ks b := by
  induction ks generalizing pre i b with
  | nil => rfl
  | cons k ks ih =>
    let rest := keys ks
    let head := unary k
    let w := pre++(head++rest)
    have eachOne (z : ℕ) (hz : z<k) : w[pre.length+z]?=some true := by
      simp [w,head,unary,RingTapeSource.unary,List.getElem?_append_right (show pre.length≤pre.length+z by omega),
        List.getElem?_append_left (show z<(List.replicate k true++[false]).length by simp;omega),
        List.getElem?_append_left (by simpa using hz : z<(List.replicate k true).length),hz]
    have last : w[pre.length+k]?=some false := by
      simp [w,head,unary,RingTapeSource.unary,List.getElem?_append_right (show pre.length≤pre.length+k by omega),
        List.getElem?_append_left (show k<(List.replicate k true++[false]).length by simp)]
    have step := field_run d body w pre.length k i safe number eachOne last b 0 rest.length
    have tail := ih (pre++head) (i+1) (body.run w (d.bind b (pre.length+k) k i))
    have len : head.length=k+1 := by simp [head,unary,RingTapeSource.unary]
    simp only [List.length_append,len,List.append_assoc,show pre.length+(k+1)=pre.length+k+1 by omega] at tail
    change passes _ _ (head++rest).length _=_
    rw [List.length_append,len]
    simp only [Nat.zero_add] at step
    exact step.trans tail

theorem each_keys (d : Fields R) (body : Program R) (safe : d.cursor∉body.changed)
    (number : d.ordinal∉body.changed) (ks : List ℕ) (b : Bank R) :
    (d.each body safe).run (keys ks) b=d.walk body (keys ks) 0 0 ks b :=
  records d body safe number [] ks 0 b

end Fields
end PhysicalPnp.RingTape
