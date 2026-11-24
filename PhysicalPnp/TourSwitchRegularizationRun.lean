import PhysicalPnp.TourSwitchRegularizationInspect
import PhysicalPnp.TourSwitchDetControl
import PhysicalPnp.TourSwitchWord

/-! Repeatedly contract a forced edge in a simple digraph of maximum
indegree and outdegree two. Handle zero/one-vertex endings before deleting
loops. Every returned word is an actual loop-free, exactly-two-in/two-out
matrix, including negative inputs and early decisions. -/
namespace PhysicalPnp.TourSwitchRegularization

open Equiv Equiv.Perm
open TourSwitchParse (Regular census validate)

structure Instance where
  size : ℕ
  board : Board size

def yesBoard : Board 3 := fun i j => decide (i≠j)
def yes : Instance := ⟨3,yesBoard⟩
def no : Instance := ⟨5,TourSwitchDet.Control.board⟩

theorem yes_regular : Regular yes.board := (TourSwitchParse.validate_iff _).mp (by decide +kernel)
theorem no_regular : Regular no.board := (TourSwitchParse.validate_iff _).mp (by decide +kernel)

theorem yes_tour : HasTour yes.board :=
  ⟨finRotate 3,by unfold Cover; decide,TourSwitchSAT.rotation_cycle 3⟩

theorem no_tour : ¬HasTour no.board :=
  fun ⟨p,h,tour⟩ => TourSwitchDet.Control.no_tour p h tour

def verdict (b : Bool) : Instance := if b then yes else no

theorem verdict_regular (b : Bool) : Regular (verdict b).board := by
  cases b
  · exact no_regular
  · exact yes_regular

theorem verdict_iff (b : Bool) : HasTour (verdict b).board ↔ b=true := by
  cases b <;> simp [verdict,yes_tour,no_tour]

/-- Allocate a concrete dense table before handing its two-index accessor
to another routine. A partially applied function cannot rebuild this array. -/
def tabulate (A : Board n) : Vector Bool (n*n) :=
  Vector.ofFn (fun k => let ij := finProdFinEquiv.symm k; A ij.1 ij.2)

def lookup (tab : Vector Bool (n*n)) (i j : Fin n) : Bool := tab.get (finProdFinEquiv (i,j))

@[simp] theorem lookup_tabulate (A : Board n) : lookup (tabulate A)=A := by
  funext i j
  let k := finProdFinEquiv (i,j)
  change (Vector.ofFn (fun a : Fin (n*n) => A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2))[k.val]=_
  rw [Vector.getElem_ofFn]
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2=_
  rw [Equiv.symm_apply_apply]

def run : (n : ℕ) → Board n → Instance
  | 0,_ => yes
  | 1,A => verdict (A 0 0)
  | k+2,A =>
    let table := tabulate (clean A)
    let G := lookup table
    match (inspect G).value with
    | .ready => ⟨k+2,G⟩
    | .stop => no
    | .force i j =>
      match finSuccEquiv' j i with
      | none => no
      | some u => run (k+1) (shrink G j u)

theorem empty_tour (A : Board 0) : HasTour A :=
  ⟨1,(fun i => Fin.elim0 i),isCycleOn_of_subsingleton _ _⟩

theorem singleton_iff (A : Board 1) : HasTour A ↔ A 0 0=true := by
  constructor
  · rintro ⟨p,h,_⟩
    simpa only [Subsingleton.elim (p 0) 0] using h 0
  · intro hit
    exact ⟨1,fun i => by simpa only [Subsingleton.elim i 0] using hit,isCycleOn_of_subsingleton _ _⟩

def Specification (A : Board n) (out : Instance) : Prop :=
  Regular out.board ∧ (HasTour out.board ↔ HasTour A) ∧ out.size≤max 5 n

theorem run_spec (n : ℕ) (A : Board n) (bound : Bounded A) : Specification A (run n A) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨yes_regular,iff_of_true yes_tour (empty_tour A),by change 3≤5; decide⟩
    | 1 =>
      exact ⟨verdict_regular _,(verdict_iff _).trans (singleton_iff A).symm,
        by change (verdict (A 0 0)).size≤5; cases A 0 0 <;> decide⟩
    | k+2 =>
      have bounded := clean_bounded A bound
      have transparent := clean_iff A
      have diagonal (i) : clean A i i=false := by simp [clean]
      rw [run,lookup_tabulate,inspect_value,action]
      by_cases good : validate (clean A) (census (clean A))=true
      · rw [if_pos good]
        exact ⟨(TourSwitchParse.validate_iff _).mp good,transparent,le_max_right ..⟩
      rw [if_neg good]
      cases found : chooseEdge (clean A) with
      | none =>
        have fail : ¬HasTour A := fun h => good ((TourSwitchParse.validate_iff _).mpr
          (terminal _ (by omega) diagonal bounded found (transparent.mpr h)))
        exact ⟨no_regular,iff_of_false no_tour fail,le_max_left ..⟩
      | some edge =>
        obtain ⟨i,j⟩ := edge
        have crit := chosen _ found
        have valid := (critical_spec _ _ _ crit).1
        cases addr : finSuccEquiv' j i with
        | none =>
          have eq : i=j := (finSuccEquiv' j).injective (addr.trans (finSuccEquiv'_at _).symm)
          simp [eq,diagonal] at valid
        | some u =>
          simp only [addr]
          obtain ⟨reg,right,sz⟩ := ih (k+1) (by omega) (shrink (clean A) j u) (shrink_bounded _ _ _ bounded)
          exact ⟨reg,right.trans ((shrink_iff _ _ _ _ crit addr).trans transparent),
            sz.trans (max_le_max_left _ (Nat.le_succ _))⟩

def word (A : Board n) : Word := let out := run n A; TourSwitchWord.encode out.board

theorem word_regular (A : Board n) (bound : Bounded A) :
    (TourSwitchWord.decode (word A)).isSome=true := by
  apply (TourSwitchWord.decode_iff _).mpr
  exact ⟨(run n A).size,TourSwitchWord.encode_length _,
    by simp only [word,TourSwitchWord.matrix_encode]; exact (run_spec n A bound).1⟩

theorem word_size (A : Board n) (bound : Bounded A) : (word A).length≤(max 5 n)^2 := by
  rw [word,TourSwitchWord.encode_length,pow_two]
  exact Nat.mul_le_mul (run_spec n A bound).2.2 (run_spec n A bound).2.2

end PhysicalPnp.TourSwitchRegularization
