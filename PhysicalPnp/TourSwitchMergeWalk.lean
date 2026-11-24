import PhysicalPnp.TourSwitchMergeOrbits

/-! Bounded orbit tests on an actual dense successor array. A step compares
one label and, on a miss, reads one successor. The tour check uses the
same array to test reachability from one vertex, including fixed points. -/
namespace PhysicalPnp.TourSwitchMerge
open Equiv Equiv.Perm

abbrev Table (n : ℕ) := Vector (Fin n) n

structure Meter (α : Type) where
  value : α
  work : ℕ

def Stores (v : Table n) (p : Permutation n) : Prop := ∀i,v.get i=p i

def walk (v : Table n) (target : Fin n) : ℕ→Fin n→Meter Bool
  | 0,_=>⟨false,1⟩
  | k+1,at_=>if at_=target then ⟨true,1⟩ else
      let tail:=walk v target k (v.get at_)
      ⟨tail.value,tail.work+2⟩

theorem walk_spec (v : Table n) (p : Permutation n) (h : Stores v p) (a b : Fin n) (k : ℕ) :
    (walk v b k a).value=true ↔ ∃j<k,(p^j) a=b := by
  induction k generalizing a with
  | zero=>simp [walk]
  | succ k ih=>
    by_cases eq : a=b
    · simp only [walk,eq,if_true,true_iff]
      exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    · rw [walk,if_neg eq,ih,h]
      constructor
      · rintro ⟨j,small,arrive⟩
        exact ⟨j+1,Nat.succ_lt_succ small,by simpa only [pow_succ,mul_apply] using arrive⟩
      · rintro ⟨j,small,arrive⟩
        cases j with
        | zero=>exact (eq arrive).elim
        | succ j=>exact ⟨j,Nat.lt_of_succ_lt_succ small,by simpa only [pow_succ,mul_apply] using arrive⟩

theorem walk_orbit (v : Table n) (p : Permutation n) (h : Stores v p) (a b : Fin n) :
    (walk v b n a).value=true ↔ p.SameCycle a b :=
  (walk_spec v p h a b n).trans (sameCycle_iff_bounded p a b).symm

theorem walk_work (v : Table n) (a b : Fin n) (k : ℕ) : (walk v b k a).work≤2*k+1 := by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>
    by_cases eq : a=b <;> simp only [walk,eq,if_true,if_false]
    · omega
    · have bound:=ih (v.get a); omega

private def fromOne (v : Table n) (a : Fin n) : List (Fin n)→Meter Bool
  | []=>⟨true,1⟩
  | b::bs=>
    let test:=walk v b n a
    if test.value then
      let tail:=fromOne v a bs
      ⟨tail.value,test.work+tail.work+1⟩
    else ⟨false,test.work+1⟩

private theorem fromOne_spec (v : Table n) (p : Permutation n) (h : Stores v p) (a : Fin n) (bs : List (Fin n)) :
    (fromOne v a bs).value=true ↔ ∀b∈bs,p.SameCycle a b := by
  induction bs with
  | nil=>simp [fromOne]
  | cons b bs ih=>
    have orbit:=walk_orbit v p h a b
    cases test : (walk v b n a).value <;> simp [fromOne,test,←ih,←orbit]

private theorem fromOne_work (v : Table n) (a : Fin n) (bs : List (Fin n)) :
    (fromOne v a bs).work≤(2*n+3)*bs.length+1 := by
  induction bs with
  | nil=>simp [fromOne]
  | cons b bs ih=>
    have bound:=walk_work v a b n
    cases test : (walk v b n a).value <;>
      simp only [fromOne,test,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.mul_succ] <;> omega

def check (v : Table n) : Meter Bool :=
  if h : 0<n then
    let seen:=fromOne v ⟨0,h⟩ (List.finRange n)
    ⟨seen.value,seen.work+n+2⟩
  else ⟨true,1⟩

theorem tour_iff (p : Permutation n) : p.IsCycleOn Set.univ ↔ ∀a b,p.SameCycle a b := by
  constructor
  · exact fun yes a b=>yes.2 (Set.mem_univ a) (Set.mem_univ b)
  · exact fun all_=>⟨p.bijective.bijOn_univ,fun _ _ _ _=>all_ _ _⟩

theorem check_spec (v : Table n) (p : Permutation n) (h : Stores v p) :
    (check v).value=true ↔ p.IsCycleOn Set.univ := by
  rw [tour_iff]
  by_cases nonempty : 0<n
  · simp only [check,dif_pos nonempty,fromOne_spec v p h,List.mem_finRange,true_imp_iff]
    exact ⟨fun all_ a b=>(all_ a).symm.trans (all_ b),fun all_ b=>all_ _ b⟩
  · simp only [check,dif_neg nonempty,true_iff]
    intro a
    exact (nonempty (Nat.zero_lt_of_lt a.isLt)).elim

theorem check_work (v : Table n) : (check v).work≤(2*n+3)*n+n+3 := by
  by_cases yes : 0<n
  · have bound:=fromOne_work v ⟨0,yes⟩ (List.finRange n)
    simp only [List.length_finRange] at bound
    simp only [check,dif_pos yes]; omega
  · simp only [check,dif_neg yes]; omega

end PhysicalPnp.TourSwitchMerge
