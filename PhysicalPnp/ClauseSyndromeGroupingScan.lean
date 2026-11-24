import PhysicalPnp.ClauseSyndromeBlock
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Bounds

/-! Enumerate only nonempty sublists up to a specified width. The underlying
length-specific recursion stops selecting as soon as its quota reaches zero. -/
namespace PhysicalPnp.ClauseSyndrome.Grouping

def candidates (k : ℕ) (xs : List α) : List (List α) :=
  (List.range (min k xs.length)).flatMap (fun j=>xs.sublistsLen (j+1))

def Eligible (k : ℕ) (xs g : List α) : Prop :=
  g.Sublist xs ∧ 0<g.length ∧ g.length≤k

theorem mem_candidates (k : ℕ) (xs g : List α) : g∈candidates k xs ↔ Eligible k xs g := by
  simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_sublistsLen,lt_min_iff,Eligible]
  constructor
  · rintro ⟨j,⟨a,_⟩,sub,sz⟩
    exact ⟨sub,by omega,by omega⟩
  · rintro ⟨sub,pos,small⟩
    have := sub.length_le
    exact ⟨g.length-1,⟨by omega,by omega⟩,sub,by omega⟩

theorem candidate_count (k : ℕ) (xs : List α) : (candidates k xs).length=
    ((List.range (min k xs.length)).map (fun j=>xs.length.choose (j+1))).sum := by
  simp only [candidates,List.length_flatMap,List.length_sublistsLen]

def cap (m k : ℕ) := k*(m+1)^k

theorem candidate_bound (k : ℕ) (xs : List α) (size : xs.length≤m) :
    (candidates k xs).length≤cap m k := by
  rw [candidate_count]
  have le (j) (mem : j∈List.range (min k xs.length)) : xs.length.choose (j+1)≤(m+1)^k := by
    have hj := List.mem_range.mp mem
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega : xs.length≤m+1) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h := List.sum_le_sum le
  simpa [cap,Nat.mul_comm] using h.trans (show
      ((List.range (min k xs.length)).map (fun _=>(m+1)^k)).sum≤k*(m+1)^k by
        simpa only [List.map_const',List.sum_replicate,List.length_range,smul_eq_mul] using
          Nat.mul_le_mul_right ((m+1)^k) (min_le_left k xs.length))

structure Trial (α : Type*) where
  value : Option α
  calls : ℕ

def seek (test : α→Bool) : List α → Trial α
  | []=>⟨none,0⟩
  | x::xs=>if test x then ⟨some x,1⟩ else
    let next := seek test xs
    ⟨next.value,next.calls+1⟩

theorem seek_value (test : α→Bool) (xs : List α) : (seek test xs).value=xs.find? test := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h : test x <;> simp [seek,List.find?,h,ih]

theorem seek_calls (test : α→Bool) (xs : List α) : (seek test xs).calls≤xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    cases h : test x <;> simp [seek,h]
    omega

theorem seek_all (test : α→Bool) (xs : List α) (absent : (seek test xs).value=none) :
    (seek test xs).calls=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h : test x <;> simp [seek,h] at absent ⊢
                  exact ih absent

def materialize (cells : Vector (Cell r) n) (gs : List (List (Fin n))) :=
  gs.map (fun g=>g.map cells.get)

def context (cells : Vector (Cell r) n) (done_ : List (List (Fin n))) :=
  columns (materialize cells done_).flatten

def trial (cells : Vector (Cell r) n) (k : ℕ) (todo : List (Fin n)) (done_ : List (List (Fin n))) :=
  let prev := context cells done_
  seek (fun g=>promotes prev (g.map cells.get)) (candidates k todo)

theorem trial_hit (cells : Vector (Cell r) n) (k : ℕ) (todo done_ g)
    (hit : (trial cells k todo done_).value=some g) :
    Eligible k todo g ∧ promotes (context cells done_) (g.map cells.get)=true := by
  rw [trial,seek_value] at hit
  exact ⟨(mem_candidates ..).mp (List.mem_of_find?_eq_some hit),List.find?_some (p:=fun ls : List (Fin n)=>promotes (context cells done_) (ls.map cells.get)) hit⟩

theorem trial_stuck (cells : Vector (Cell r) n) (k : ℕ) (todo done_) :
    (trial cells k todo done_).value=none ↔
      ∀g,Eligible k todo g → promotes (context cells done_) (g.map cells.get)=false := by
  simp only [trial,seek_value,List.find?_eq_none,mem_candidates,Bool.not_eq_true]

end PhysicalPnp.ClauseSyndrome.Grouping
