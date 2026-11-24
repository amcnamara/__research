import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! The rooted determinant of a deterministic successor map detects whether
all vertices reach the root. For a permutation this means exactly one orbit.
This is the one-successor case of the directed matrix-tree theorem; see
Seth Chaiken, *A Combinatorial Proof of the All Minors Matrix Tree Theorem*,
https://doi.org/10.1137/0603033. -/
namespace PhysicalPnp.TourSwitchDet

open scoped BigOperators Matrix

variable {V : Type*} [DecidableEq V]

abbrev Other (r : V) := {i : V // i≠r}

def delta (i j : V) : ℚ := if i=j then 1 else 0

/-- Delete the root row and root column of the outdegree Laplacian I−P. -/
def minor (r : V) (f : V→V) : Matrix (Other r) (Other r) ℚ :=
  fun i j=>delta i.val j.val-delta (f i.val) j.val

def Reaches (r : V) (f : V→V) (i : V) : Prop := ∃t : ℕ,f^[t] i=r

omit [DecidableEq V] in
private theorem reaches_self (r : V) (f : V→V) : Reaches r f r := ⟨0,rfl⟩

omit [DecidableEq V] in
private theorem next_reaches (r : V) (f : V→V) (i : Other r) : Reaches r f i.val ↔ Reaches r f (f i.val) := by
  constructor
  · rintro ⟨t,hit⟩
    cases t with
    | zero=>exact (i.property hit).elim
    | succ k=>exact ⟨k,by simpa only [Function.iterate_succ_apply] using hit⟩
  · rintro ⟨t,hit⟩
    exact ⟨t+1,by simpa only [Function.iterate_succ_apply] using hit⟩

open Classical in
private noncomputable def height (r : V) (f : V→V) (all : ∀i,Reaches r f i) (i : V) := Nat.find (all i)

private theorem decreases (r : V) (f : V→V) (all : ∀i,Reaches r f i) (i : Other r) :
    height r f all (f i.val)<height r f all i.val := by
  classical
  have hit : (f^[height r f all i.val]) i.val=r := Nat.find_spec (all _)
  cases h : height r f all i.val with
  | zero=>rw [h] at hit; exact (i.property hit).elim
  | succ k=>
    rw [h,Function.iterate_succ_apply] at hit
    exact Nat.lt_succ_of_le (Nat.find_min' (all _) hit)

/-- A strict decrease along every nonzero off-diagonal row entry removes
all nonidentity Leibniz terms, even when the heights have ties. -/
private theorem triangular {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ) (d : I→ℕ)
    (diag : ∀i,A i i=1) (desc : ∀i j,i≠j→A i j≠0→d j<d i) : A.det=1 := by
  classical
  rw [Matrix.det_apply',Finset.sum_eq_single 1]
  · simp [diag]
  · intro σ _ moved
    suffices bad : (∏i,A (σ i) i)=0 by simp [bad]
    by_contra nz
    have edges (i) : A (σ i) i≠0 := fun h=>nz (Finset.prod_eq_zero (Finset.mem_univ _) h)
    have weak (i) : d i≤d (σ i) := by
      by_cases fix : σ i=i
      · rw [fix]
      · exact (desc _ _ fix (edges i)).le
    obtain ⟨j,change⟩ : ∃j, σ j≠j := by
      by_contra! h
      exact moved (Equiv.ext h)
    have impossible:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>weak i)
      ⟨j,Finset.mem_univ _,desc _ _ change (edges j)⟩
    rw [Equiv.sum_comp σ d] at impossible
    exact (lt_irrefl _ impossible).elim
  · simp

variable [Fintype V]

theorem cofactor_one (r : V) (f : V→V) (all : ∀i,Reaches r f i) : (minor r f).det=1 := by
  classical
  apply triangular _ (fun i=>height r f all i.val)
  · intro i
    have lt:=decreases r f all i
    have moved : f i.val≠i.val := fun eq=>by rw [eq] at lt; omega
    simp [minor,delta,moved]
  · intro i j ne nz
    have diff : i.val≠j.val := fun eq=>ne (Subtype.ext eq)
    have hit : f i.val=j.val := by
      by_contra no
      exact nz (by simp [minor,delta,diff,no])
    rw [←hit]
    exact decreases r f all i

private theorem delta_sum (r v : V) (u : V→ℚ) (ur : u r=0) :
    (∑j : Other r,delta v j.val*u j.val)=u v := by
  classical
  by_cases root : v=r
  · subst v
    rw [ur]
    apply Finset.sum_eq_zero
    intro j _
    simp [delta,Ne.symm j.property]
  · let k : Other r:=⟨v,root⟩
    rw [Finset.sum_eq_single k]
    · simp [k,delta]
    · intro j _ ne
      have different : v≠j.val := fun h=>ne (Subtype.ext h.symm)
      simp [delta,different]
    · simp

/-- Applying the reduced matrix to a potential whose extension is zero at the root. -/
theorem action (r : V) (f : V→V) (u : V→ℚ) (ur : u r=0) (i : Other r) :
    ((minor r f) *ᵥ (fun j=>u j.val)) i=u i.val-u (f i.val) := by
  simp only [Matrix.mulVec,dotProduct,minor,sub_mul,Finset.sum_sub_distrib,delta_sum r _ u ur]

theorem cofactor_zero (r : V) (f : V→V) (missing : ¬ ∀i,Reaches r f i) : (minor r f).det=0 := by
  classical
  obtain ⟨v,never⟩:=not_forall.mp missing
  have nonroot : v≠r := fun eq=>never (eq ▸ reaches_self r f)
  let u (i : V) : ℚ := if Reaches r f i then 0 else 1
  have ur : u r=0 := if_pos (reaches_self r f)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i=>u i.val,?_,?_⟩
  · intro zero
    have atV := congrFun zero (⟨v,nonroot⟩ : Other r)
    simp [u,never] at atV
  · funext i
    rw [action r f u ur]
    simp [u,next_reaches r f i]

omit [DecidableEq V] in
/-- The indicator includes the one-vertex permutation, whose reduced matrix is empty. -/
theorem cycle_iff (r : V) (p : Equiv.Perm V) : p.IsCycleOn Set.univ ↔ ∀i,Reaches r p i := by
  constructor
  · intro h i
    obtain ⟨k,step⟩:=(h.2 (Set.mem_univ i) (Set.mem_univ r)).exists_nat_pow_eq
    exact ⟨k,by simpa only [Equiv.Perm.coe_pow] using step⟩
  · intro all
    have same (i : V) : p.SameCycle i r := by
      obtain ⟨k,step⟩:=all i
      exact ⟨(k:ℤ),by simpa only [zpow_natCast,Equiv.Perm.coe_pow] using step⟩
    exact ⟨p.bijective.bijOn_univ,fun i _ j _=>(same i).trans (same j).symm⟩

open Classical in
theorem cofactor_cycle (r : V) (p : Equiv.Perm V) :
    (minor r p).det=if p.IsCycleOn Set.univ then 1 else 0 := by
  by_cases single : p.IsCycleOn Set.univ
  · simpa only [if_pos single] using cofactor_one r p ((cycle_iff r p).mp single)
  · simpa only [if_neg single] using cofactor_zero r p (fun all=>single ((cycle_iff r p).mpr all))

end PhysicalPnp.TourSwitchDet
