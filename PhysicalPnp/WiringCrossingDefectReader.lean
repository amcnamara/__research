import PhysicalPnp.WiringCrossingDefect
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-! A partial reader of ordered exact-one junctions. The same six-periodic
row multipliers and candidate assignment are tried on every parsed file.
Both answers are checked against its actual numeric names. -/
namespace PhysicalPnp.WiringCrossingDefect.Reader
open Std.Sat
open SharingCircle (Triple)

structure Station (V : Type) where
  window : Triple V
  dataRow : Triple V
  copyRow : Triple V
  deriving DecidableEq

def Station.rows (s : Station V) := s.window.rows ++ s.dataRow.rows ++ s.copyRow.rows

def unpack : CNF V → List (Triple V)
  | [(a,true),(b,true),(c,true)] :: _ :: _ :: _ :: rest => ⟨a,b,c⟩ :: unpack rest
  | _ => []

def stations : List (Triple V) → List (Station V)
  | a :: b :: c :: rest => ⟨a,b,c⟩ :: stations rest
  | _ => []

def mounted (ss : List (Station V)) : CNF V := ss.flatMap Station.rows

def parse [DecidableEq V] (F : CNF V) : Option (List (Station V)) :=
  let ss := stations (unpack F)
  if mounted ss=F then some ss else none

theorem parse_sound [DecidableEq V] (F : CNF V) (ss : List (Station V))
    (h : parse F=some ss) : mounted ss=F := by
  unfold parse at h
  dsimp only at h
  split at h <;> simp_all

private theorem unpack_rows (t : Triple V) (F : CNF V) : unpack (t.rows++F)=t::unpack F := rfl

private theorem regroup (ss : List (Station V)) :
    stations (unpack (mounted ss))=ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [mounted,List.flatMap_cons,Station.rows,List.append_assoc,unpack_rows]
    exact congrArg (s :: ·) ih

@[simp] theorem parse_mounted [DecidableEq V] (ss : List (Station V)) : parse (mounted ss)=some ss := by
  simp [parse,regroup]

def value (x : V→ZMod 3) (t : Triple V) : ZMod 3 := x t.a+x t.b+x t.c

def weight (i : ℕ) := charge (i : Fin 6)
def correction (i : ℕ) := -weight i-charge ((SharingCircle.rot 6).symm (i : Fin 6))

def names (s : Station V) := s.window.sites ++ s.dataRow.sites ++ s.copyRow.sites

/-- Linear combination of all actual junction sums, including the copy and both auxiliary legs. -/
def score (ss : List (Station V)) (x : V→ZMod 3) : ZMod 3 :=
  ∑ i : Fin ss.length, let s := ss.get i
    weight i.val*value x s.window + correction i.val*value x s.dataRow - correction i.val*value x s.copyRow

/-- The actual coefficient loop uses one indexed array of stations throughout all probes. -/
def scoreArray (ss : Array (Station V)) (x : V→ZMod 3) : ZMod 3 :=
  ∑ i : Fin ss.size, let s := ss[i]
    weight i.val*value x s.window + correction i.val*value x s.dataRow - correction i.val*value x s.copyRow

@[simp] theorem scoreArray_eq (ss : List (Station V)) (x : V→ZMod 3) :
    scoreArray ss.toArray x=score ss x := by
  simp [scoreArray,score,List.get_eq_getElem]

def rhs (ss : List (Station V)) : ZMod 3 := ∑ i : Fin ss.length,weight i.val

def spike [DecidableEq V] (v u : V) : ZMod 3 := if u=v then 1 else 0

/-- Only names actually appearing in the parsed rows are probed. -/
def obstruction [DecidableEq V] (ss : List (Station V)) : Bool :=
  let table := ss.toArray
  decide (rhs ss≠0) && (ss.flatMap names).all (fun v=>decide (scoreArray table (spike v)=0))

private theorem score_eq_rhs (ss : List (Station V)) (a : V→Bool) (sat : (mounted ss).eval a=true) :
    score ss (fun v=>(a v).toNat)=rhs ss := by
  have each : ∀s∈ss, s.window.Holds a ∧ s.dataRow.Holds a ∧ s.copyRow.Holds a := by
    change ((ss.flatMap Station.rows).all (CNF.Clause.eval a))=true at sat
    rw [List.all_flatMap,List.all_eq_true] at sat
    intro s hs
    have eq : s.rows.eval a=true := sat s hs
    simpa [Station.rows,CNF.eval_append,Triple.checked,and_assoc] using eq
  apply Finset.sum_congr rfl
  intro i _
  have hs := each (ss.get i) (List.get_mem ss i)
  have one (t : Triple V) (h : t.Holds a) : value (fun v=>(a v).toNat) t=1 := by
    simpa [value,Triple.Holds] using congrArg (fun v : ℕ=>(v:ZMod 3)) h
  simp only [one _ hs.1,one _ hs.2.1,one _ hs.2.2,mul_one,add_sub_cancel_right]

private theorem score_expand [DecidableEq V] (ss : List (Station V)) (x : V→ZMod 3) :
    score ss x=∑v ∈ (ss.flatMap names).toFinset,score ss (spike v)*x v := by
  classical
  let U := (ss.flatMap names).toFinset
  have expand (v : V) (hv : v∈U) : (∑i∈U,spike i v*x i)=x v := by simp [spike,hv,eq_comm]
  have val (t : Triple V) (h : ∀v∈t.sites,v∈U) :
      (∑v∈U,value (spike v) t*x v)=value x t := by
    simp only [value,add_mul,Finset.sum_add_distrib]
    rw [expand _ (h _ (by simp [Triple.sites])),expand _ (h _ (by simp [Triple.sites])),
        expand _ (h _ (by simp [Triple.sites]))]
  change _=∑v∈U,_
  unfold score
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let s := ss.get i
  have occ (v : V) (h : v∈names s) : v∈U := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s,List.get_mem ss i,h⟩)
  have w (v : V) (h : v∈s.window.sites) := occ v (by simp [names,h])
  have d (v : V) (h : v∈s.dataRow.sites) := occ v (by simp [names,h])
  have c (v : V) (h : v∈s.copyRow.sites) := occ v (by simp [names,h])
  change _=∑v∈U, (weight _*value (spike v) s.window+correction _*value (spike v) s.dataRow-correction _*value (spike v) s.copyRow)*x v
  rw [←val _ w,←val _ d,←val _ c]
  simp only [sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem obstruction_sound [DecidableEq V] (ss : List (Station V)) (found : obstruction ss=true) :
    ¬∃a,(mounted ss).eval a=true := by
  simp only [obstruction,scoreArray_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at found
  rintro ⟨a,ok⟩
  apply found.1
  rw [←score_eq_rhs ss a ok,score_expand]
  exact Finset.sum_eq_zero (fun i hi=>by rw [found.2 i (List.mem_toFinset.mp hi),zero_mul])

/-- True data and copy names, or the first auxiliary name when the data is false. -/
def selectedNames (ss : List (Station V)) : List V :=
  (List.ofFn fun i : Fin ss.length=>let s := ss.get i
    if selected (i.val : Fin 6) then [s.dataRow.a,s.copyRow.a] else [s.dataRow.b]).flatten

def candidate [DecidableEq V] (ss : List (Station V)) (v : V) : Bool := (selectedNames ss).contains v

def check [DecidableEq V] (F : CNF V) : Option Bool := do
  let ss ← parse F
  let positives := selectedNames ss
  if F.eval positives.contains then some true
  else if obstruction ss then some false else none

theorem check_sound [DecidableEq V] {F : CNF V} {b : Bool} (h : check F=some b) :
    (∃a,F.eval a=true) ↔ b=true := by
  unfold check at h
  cases p : parse F with
  | none => simp [p] at h
  | some ss =>
    rw [p] at h
    dsimp only [Bind.bind,Option.bind] at h
    split at h
    next yes =>
      cases h
      simp only [iff_true]
      exact ⟨_,yes⟩
    next _ =>
      split at h
      next no =>
        have bad := obstruction_sound ss no
        rw [parse_sound F ss p] at bad
        simp_all
      next _ => contradiction

def read (x : Word) : Option Bool := (HistoryCNF.parse x).bind check

theorem read_sound {x : Word} {b : Bool} (h : read x=some b) :
    HistoryCNF.BinarySAT x ↔ b=true := by
  obtain ⟨F,parsed,hit⟩ := Option.bind_eq_some_iff.mp h
  simpa [HistoryCNF.BinarySAT,parsed] using check_sound hit

end PhysicalPnp.WiringCrossingDefect.Reader
