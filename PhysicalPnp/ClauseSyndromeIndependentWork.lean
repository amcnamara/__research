import PhysicalPnp.ClauseSyndromeIndependentSolver
import PhysicalPnp.ClauseSyndromeAxisWork

/-! Resource counts for the Gaussian preprocessing and the subsequent matching
instance. One reduction replaces a finite signal by its representative at one
pivot. Axis probes count the specific arc and path lookups of the flow solver. -/
namespace PhysicalPnp.ClauseSyndrome.Independent

open scoped symmDiff

structure Meter (α : Type) where
  value : α
  tests : ℕ
  updates : ℕ

/-- The same pivot recursion as `gauss`, retaining the number of signals touched.
The instrumented implementation shares the eliminated tail of each pivot. -/
def queryWork : (xs : List (Signal r)) → Signal r → Bool × ℕ
  | [],t=>(decide (t=∅),0)
  | a::xs,t=>
    if h : a.Nonempty then
      let f:=reduceAt a (a.min' h)
      let rest:=queryWork (xs.map f) (f t)
      (rest.1,xs.length+1+rest.2)
    else queryWork xs t
termination_by xs _=>xs.length

theorem query_spec (xs : List (Signal r)) (t : Signal r) :
    (queryWork xs t).1=gauss xs t ∧ (queryWork xs t).2=reductions xs t := by
  fun_induction queryWork xs t with
  | case1=>simp [queryWork,gauss,reductions]
  | case2 a xs t h f ih=>
    simp only [queryWork,gauss,reductions,dif_pos h]
    have result : (queryWork (xs.map f) (f t)).1=gauss (xs.map f) (f t) ∧
        (queryWork (xs.map f) (f t)).2=reductions (xs.map f) (f t) := by simpa using ih
    exact ⟨result.1,congrArg (xs.length+1+·) result.2⟩
  | case3 a xs t h ih=>simpa only [queryWork,gauss,reductions,dif_neg h] using ih

def checkWork : List (Signal r) → Meter Bool
  | []=>⟨true,0,0⟩
  | a::xs=>
    let now:=queryWork xs a
    if now.1 then ⟨false,1,now.2⟩ else
    let rest:=checkWork xs
    ⟨rest.value,rest.tests+1,now.2+rest.updates⟩

def chooseWork : List (Signal r) → Signal r → Meter (Option (List Bool))
  | [],t=>⟨if t=∅ then some [] else none,0,0⟩
  | a::xs,t=>
    let now:=queryWork xs t
    let take:= !now.1
    let rest:=chooseWork xs (if take then a ∆ t else t)
    ⟨rest.value.map (take::·),rest.tests+1,now.2+rest.updates⟩

private theorem cube (n : ℕ) : n^2+n^3≤(n+1)^3 := by ring_nf; omega

theorem check_budget (xs : List (Signal r)) :
    (checkWork xs).value=check xs ∧ (checkWork xs).tests≤xs.length ∧
    (checkWork xs).updates≤xs.length^3 := by
  induction xs with
  | nil=>simp [checkWork,check]
  | cons a xs ih=>
    cases g : gauss xs a <;>
      simp only [checkWork,check,(query_spec xs a).1,(query_spec xs a).2,g,Bool.false_eq_true,if_false,if_true,Bool.not_false,
        Bool.not_true,Bool.false_and,Bool.true_and,List.length_cons]
    · exact ⟨ih.1,by omega,Nat.le_trans (Nat.add_le_add (reduction_bound ..) ih.2.2) (cube _)⟩
    · exact ⟨trivial,by omega,(reduction_bound ..).trans ((Nat.le_add_right _ _).trans (cube _))⟩

theorem choose_budget (xs : List (Signal r)) (t : Signal r) :
    (chooseWork xs t).value=(Rails.chooseBits xs t).value ∧ (chooseWork xs t).tests=xs.length ∧
    (chooseWork xs t).updates≤xs.length^3 := by
  induction xs generalizing t with
  | nil=>simp [chooseWork,Rails.chooseBits]
  | cons a xs ih=>
    obtain ⟨v,c,u⟩ := ih (if !gauss xs t then a ∆ t else t)
    simp only [chooseWork,Rails.chooseBits,(query_spec xs t).1,(query_spec xs t).2,List.length_cons,v,c,true_and]
    exact (Nat.add_le_add (reduction_bound ..) u).trans (cube _)

/-- The schedule skips target recovery when a dependent generator is found. -/
def prepareWith (xs : List (Signal r)) (t : Signal r) : Meter (Option (Signal xs.length)) :=
  let guard:=checkWork xs
  if guard.value then
    let coord:=chooseWork xs t
    ⟨coord.value.map (positions xs.length),guard.tests+coord.tests,guard.updates+coord.updates⟩
  else ⟨none,guard.tests,guard.updates⟩

def preparation (cs : List (Cell r)) (t : Signal r) := prepareWith (basis cs) t

theorem preparation_value (cs : List (Cell r)) (t : Signal r) :
    (preparation cs t).value=(if recognized cs then coordinates cs t else none) := by
  simp [preparation,prepareWith,recognized,coordinates,targetFor,(check_budget _).1,(choose_budget _ _).1]
  split <;> rfl

theorem preparation_budget (cs : List (Cell r)) (t : Signal r) :
    (preparation cs t).tests ≤ 2*(basis cs).length ∧
    (preparation cs t).updates ≤ 2*(basis cs).length^3 := by
  obtain ⟨_,a,b⟩ := check_budget (basis cs)
  obtain ⟨_,c,d⟩ := choose_budget (basis cs) t
  simp only [preparation,prepareWith]
  split <;> dsimp only <;> exact ⟨by omega,by omega⟩

/-- Total Gaussian calls, signal reductions, max-flow calls, and flow probes
on the actual successful coordinate-recovery branch. There is no enumeration
of the coefficient space or of the syndrome space in these operations. -/
theorem polynomial (cs : List (Cell r)) (t : Signal r) (u : Signal (basis cs).length) :
    (preparation cs t).tests ≤ 4*cs.length ∧
    (preparation cs t).updates ≤ 2*(2*cs.length)^3 ∧
    (Axis.report (axisCells cs) u).trials ≤ 2*cs.length ∧
    (Axis.report (axisCells cs) u).probes ≤ 2*cs.length*Axis.probeCap (basis cs).length cs.length := by
  have size:=basis_length cs
  obtain ⟨a,b⟩:=preparation_budget cs t
  obtain ⟨c,d⟩:=Axis.work (axisCells cs) u
  have len : (axisCells cs).length=cs.length := by simp [axisCells,axisCellsWith]
  rw [len] at c d
  exact ⟨by omega,b.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left size _)),c,d⟩

end PhysicalPnp.ClauseSyndrome.Independent
