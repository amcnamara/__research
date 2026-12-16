import SafeFindChoice

/-! Backtrack only inside a single constant template. The state sets
are never multiplied across a row in the costed caller. -/
namespace SafeFind.Print

open TwoIndependentStripReadings

abbrev PairState := TwoIndependentStripReadings.State
abbrev Hop := PairState × Column × PairState
abbrev Trail := List Hop

def col (x : Hop) := x.2.1
def next (x : Hop) := x.2.2

def pick (s : PairState) (c : Column) (l : List Column) (t : PairState) :=
  ((transfer s c).find? (fun j => (paths j l).contains t)).getD A

def trail (s : PairState) : List Column → PairState → Trail
  | [], _ => []
  | c::l, t => let v := pick s c l t; (s,c,v)::trail v l t

inductive Walk : PairState → PairState → Trail → Prop where
  | stay (s : PairState) : Walk s s []
  | hop {s m t : PairState} {c : Column} {l : Trail} (link : m∈transfer s c)
      (rest : Walk m t l) : Walk s t ((s,c,m)::l)

variable {s m t : PairState} {c : Column} {u v : List Column} {l r : Trail}

theorem distributed (u : List Column) (l : List PairState) :
    u.foldl (fun a c => a.flatMap (fun t => transfer t c)) l =
    l.flatMap (fun t => paths t u) := by
  induction u generalizing l with
  | nil => simp [paths]
  | cons c u ih =>
    rw [List.foldl_cons,ih,List.flatMap_assoc]
    have e (s : PairState) : paths s (c::u) = (transfer s c).flatMap (fun t => paths t u) := by
      rw [paths,List.foldl_cons,List.flatMap_singleton,ih]
    simp only [e]

theorem pass_cons (s t : PairState) (c : Column) (u : List Column) :
    pass s (c::u) t ↔ ∃ m ∈ transfer s c, pass m u t := by
  simp only [pass,paths,List.foldl_cons,List.flatMap_singleton,List.contains_iff_mem]
  rw [distributed u,List.mem_flatMap]
  rfl

theorem pass_pick (ok : pass s (c::u) t) :
    pick s c u t ∈ transfer s c ∧ pass (pick s c u t) u t := by
  have non : ((transfer s c).find? (fun j => (paths j u).contains t)).isSome = true :=
    List.find?_isSome.mpr ((pass_cons ..).mp ok)
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp non
  rw [pick,h,Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some h,List.find?_some (p:=fun j => (paths j u).contains t) h⟩

theorem realize (ok : pass s u t) : Walk s t (trail s u t) := by
  induction u generalizing s with
  | nil =>
    have e : t = s := by simpa only [pass,paths,List.foldl_nil,List.contains_iff_mem,
      List.mem_singleton] using ok
    subst t
    exact Walk.stay s
  | cons c u ih =>
    obtain ⟨a,b⟩ := pass_pick ok
    exact Walk.hop a (ih b)

theorem Walk.passable (h : Walk s t l) : pass s (l.map col) t := by
  induction h with
  | stay => simp [pass,paths]
  | hop a _ ih =>
    rw [List.map_cons,pass_cons]
    exact ⟨_,a,ih⟩

theorem Walk.join (h : Walk s m l) (q : Walk m t r) : Walk s t (l++r) := by
  induction h with
  | stay => exact q
  | hop a _ ih => exact Walk.hop a (ih q)

theorem Walk.cut (h : Walk s t (l++r)) : ∃ m, Walk s m l ∧ Walk m t r := by
  induction l generalizing s with
  | nil => exact ⟨s,Walk.stay s,h⟩
  | cons x l ih =>
    rw [List.cons_append] at h
    cases h with
    | hop a b =>
      obtain ⟨m,p,q⟩ := ih b
      exact ⟨m,Walk.hop a p,q⟩

theorem Walk.valid (h : Walk s t l) (x : Hop) (mem : x∈l) : next x ∈ transfer x.1 (col x) := by
  induction h with
  | stay => simp at mem
  | hop a _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact a
    · exact ih mem

@[simp] theorem trail_map (s : PairState) (u : List Column) (t : PairState) :
    (trail s u t).map col = u := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => rw [trail,List.map_cons,ih]; rfl

@[simp] theorem trail_length (s : PairState) (u : List Column) (t : PairState) :
    (trail s u t).length = u.length := by
  simpa only [List.length_map] using congrArg List.length (trail_map s u t)

theorem trail_split (s : PairState) (u v : List Column) (t : PairState) :
    ∃ m l, l.map col = u ∧ trail s (u++v) t = l ++ trail m v t := by
  induction u generalizing s with
  | nil => exact ⟨s,[],rfl,rfl⟩
  | cons c u ih =>
    obtain ⟨m,l,e,h⟩ := ih (pick s c (u++v) t)
    refine ⟨m,(s,c,pick s c (u++v) t)::l,congrArg (c :: ·) e,?_⟩
    rw [List.cons_append,trail,h]
    rfl

end SafeFind.Print
