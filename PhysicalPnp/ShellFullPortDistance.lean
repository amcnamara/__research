import PhysicalPnp.ShellFullPort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! On the cubical surface of dimension at least two the wave from the origin
reaches a site in the sum of its coordinates. Every positive-height site has
a surface neighbor one level closer; every port changes height by one. -/

namespace PhysicalPnp.ShellFullPort.Wave

open ShellSerial
open scoped BigOperators

def height (p : Site k m) : ℕ := ∑ i, (p.val i).val

theorem origin_height (d m : ℕ) : height (origin d m)=0 := by simp [height,origin]

theorem height_zero (p : Site (d+1) m) : height p=0 ↔ p=origin d m := by
  constructor
  · intro zero
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h : (p.val i).val≤height p :=
      Finset.single_le_sum (f:=fun j=>(p.val j).val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [zero] at h
    exact Nat.eq_zero_of_le_zero h
  · rintro rfl
    exact origin_height d m

theorem height_bound (p : Site k m) : height p≤k*(m+1) := by
  calc
    height p ≤ ∑ _i : Fin k, (m+1) :=
      Finset.sum_le_sum (fun i _=>by have := (p.val i).isLt; omega)
    _ = _ := by simp

private theorem same_others (p q : Site k m) (i : Fin k)
    (other : ∀j,j≠i→q.val j=p.val j) :
    height q+(p.val i).val=height p+(q.val i).val := by
  unfold height
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j=>(q.val j).val) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j=>(p.val j).val) i]
  have eq (j : {j : Fin k // j≠i}) : (q.val j.val).val=(p.val j.val).val :=
    congrArg Fin.val (other j.val j.property)
  simp only [eq]
  omega

theorem neighboring (p q : Site k m) (z : Port k) (touch : neighbor p z=some q) :
    height q+1=height p ∨ height p+1=height q := by
  obtain ⟨step,others⟩ := (shift_iff p.val q.val z).mp ((neighbor_iff p q z).mp touch)
  have balance := same_others p q z.1 others
  cases side : z.2 <;> simp only [side,Bool.false_eq_true,if_false,if_true] at step <;> omega

private theorem descending_coordinates (p : Site (d+2) m) (nonzero : 0<height p) :
    ∃ i j, 0<(p.val i).val ∧ j≠i ∧ (p.val j=0 ∨ p.val j=Fin.last (m+1)) := by
  have positive : ∃ i,0<(p.val i).val := by
    by_contra! zero
    have low : height p=0 := Finset.sum_eq_zero (fun i _=>Nat.eq_zero_of_le_zero (zero i))
    omega
  by_cases boundaryZero : ∃j,p.val j=0
  · obtain ⟨i,pos⟩:=positive
    obtain ⟨j,hj⟩:=boundaryZero
    refine ⟨i,j,pos,?_,Or.inl hj⟩
    rintro rfl
    simp [hj] at pos
  · obtain ⟨j,endpt⟩ : ∃j,p.val j=0 ∨ p.val j=Fin.last (m+1) := by
      simpa [exposed] using (exposed_iff p.val).mpr p.property
    obtain ⟨i,separate⟩ := exists_ne j
    have mag : (p.val i).val≠0 := fun h=>boundaryZero ⟨i,Fin.ext h⟩
    exact ⟨i,j,Nat.zero_lt_of_ne_zero mag,Ne.symm separate,endpt⟩

theorem predecessor (p : Site (d+2) m) (nonzero : 0<height p) :
    ∃ z q, neighbor p z=some q ∧ height q+1=height p := by
  obtain ⟨i,j,pos,different,face⟩ := descending_coordinates p nonzero
  let lower : Fin (m+2) := ⟨(p.val i).val-1,by have := (p.val i).isLt; omega⟩
  let coords := Function.update p.val i lower
  have fixed : coords j=p.val j := Function.update_of_ne different _ _
  let q : Site (d+2) m := ⟨coords,by
    intro inside
    rcases face with boundary|boundary
    · have h := (inside j).1
      rw [fixed,boundary] at h
      exact (Nat.not_lt_zero _ h)
    · have h := (inside j).2
      rw [fixed,boundary] at h
      exact Nat.not_succ_le_self _ h⟩
  have others (a) (away : a≠i) : q.val a=p.val a := Function.update_of_ne away _ _
  have reduced : (q.val i).val+1=(p.val i).val := by
    change (Function.update p.val i lower i).val+1=_
    simp only [Function.update_self,lower]
    omega
  have touch : neighbor p (i,false)=some q :=
    (neighbor_iff ..).mpr ((shift_iff ..).mpr ⟨reduced,others⟩)
  have balance := same_others p q i others
  exact ⟨(i,false),q,touch,by omega⟩

end PhysicalPnp.ShellFullPort.Wave
