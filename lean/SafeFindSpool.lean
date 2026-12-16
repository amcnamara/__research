import SafeFindQueue

/-! The whole strip closes simultaneously on both long wires and on
the entire queue of upper outputs. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def Spool (k : ℕ) (ss : Lineup) (w : Word) :=
  ∃ v s l, v.length=k ∧ Queue ss v v (l.map col) ∧ Glued s s l ∧ Original l w

variable {l r : Trail} {s t m : PairState} {p q w : Word} {f : Bool}
    {k b : ℕ} {u v : Line} {rs : Matrix}

theorem merge (a : Original l p) (b : Original r q) : Original (l++r) (p++q) := by
  induction a with
  | nil => exact b
  | add h _ ih => rw [List.append_assoc]; exact .add h ih

theorem glue (a : Glued s m l) (b : Glued m t r) : Glued s t (l++r) := by
  induction a with
  | start => exact b
  | move _ ih => exact .move (ih b)

theorem cut (a : Glued s t (l++r)) : ∃ m, Glued s m l ∧ Glued m t r := by
  induction l generalizing s with
  | nil => exact ⟨_,.start _,a⟩
  | cons x l ih =>
    cases a with
    | move next =>
      obtain ⟨m,h,g⟩ := ih next
      exact ⟨_,.move h,g⟩

theorem from_rows (sp : 18*b+10 ≤ k) (h : Series k b f rs u v s t w) :
    ∃ l : Trail, Queue (rows k b f rs) (lineC k b u) (lineC k b v) (l.map col) ∧
      Glued s t l ∧ Original l w := by
  induction h with
  | done => exact ⟨[],Queue.empty,.start _,.nil⟩
  | @more f r rs v u w s t m p q l x head along bits _ ih =>
    obtain ⟨rest,ok,tie,wires⟩ := ih
    refine ⟨l++rest,?_,glue along tie,merge bits wires⟩
    rw [List.map_append,head]
    exact (three sp ..).append ok

theorem divide_trail {a d : List Column} (ok : l.map col = a++d) :
    ∃ j z : Trail, l=j++z ∧ j.map col=a ∧ z.map col=d := by
  have e := congrArg List.length ok
  simp only [List.length_map,List.length_append] at e
  have wrap : (l.take a.length).map col ++ (l.drop a.length).map col = a++d := by
    rw [←List.map_append,List.take_append_drop,ok]
  exact ⟨l.take a.length,l.drop a.length,(List.take_append_drop ..).symm,
    List.append_inj wrap (by simp; omega)⟩

theorem into_rows (sp : 18*b+10 ≤ k) (used : rs≠[])
    (fit : Queue (rows k b f rs) (lineC k b u) (lineC k b v) (l.map col))
    (tie : Glued s t l) (bits : Original l w) :
    Series k b f rs u v s t w := by
  induction rs generalizing f s u l w with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨a,d,j,e,q,tail⟩ := Queue.split fit
    obtain ⟨l₁,l₂,rfl,ha,hd⟩ := divide_trail e
    obtain ⟨m,c,d'⟩ := cut tie
    obtain ⟨w₁,w₂,rfl,z,h⟩ := bits.split
    by_cases last : rs=[]
    · subst rs
      obtain ⟨rfl,rfl⟩ := Queue.trivial tail
      have empty : l₂=[] := by simpa using hd
      subst l₂
      cases h
      cases d'
      obtain ⟨_,_,_,_,_,rfl,A,B,C⟩ := bands_back sp (widthC sp u) q
      obtain ⟨x,rfl,rfl⟩ := pickCross A.palette B.palette
      rw [A.unique segmentA,B.unique (segmentB sp),C.unique (segmentC sp)] at ha
      exact .more ha c z (.done false v _)
    · obtain ⟨u',x,rfl,eq⟩ := links_back sp q
      exact .more (ha.trans eq) c z (ih last (hd.symm ▸ tail) d' h)

theorem spool_iff (sp : 18*b+10 ≤ k) (used : rs≠[]) :
    Spool k (rows k b true rs) w ↔ Body k b rs w := by
  constructor
  · rintro ⟨v,s,l,sz,fit,tie,bits⟩
    obtain ⟨u,rfl⟩ := last_line sp sz fit used
    exact ⟨_,_,into_rows sp used fit tie bits⟩
  · rintro ⟨u,s,series⟩
    obtain ⟨l,fit,tie,bits⟩ := from_rows sp series
    exact ⟨_,_,_,widthC sp u,fit,tie,bits⟩

#print axioms spool_iff
end SafeFind.Raw
