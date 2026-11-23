import PhysicalPnp.HotChain
import Mathlib.Algebra.BigOperators.Fin

/-! A square of unit ferromagnetic bonds can copy a sign to distinct boundary
terminals with controlled energy even when the stored signs are inconsistent. -/

namespace PhysicalPnp.IsingConsensus

open HotChain (mismatch)

theorem triangle (a b c : Bool) : mismatch a c ≤ mismatch a b + mismatch b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem mismatch_zero (a b : Bool) : mismatch a b=0 ↔ a=b := by
  cases a <;> cases b <;> decide

theorem path_lower (n : ℕ) (a b : Bool) (x : HotChain.Spins n) :
    mismatch a b ≤ HotChain.energy n a b x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    exact (triangle a (x 0) b).trans (Nat.add_le_add_left (ih (x 0) (Fin.tail x)) _)

theorem path_flat (n : ℕ) (a b : Bool) : HotChain.energy n a b (fun _ => a)=mismatch a b := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [HotChain.energy,(mismatch_zero a a).mpr rfl,zero_add] using ih

def line (s : Fin (k+1) → Bool) := ∑ j : Fin k, mismatch (s j.castSucc) (s j.succ)

theorem constant_of_line (s : Fin (k+1) → Bool) (h : line s=0) (i : Fin (k+1)) : s i=s 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have bound : mismatch (s j.castSucc) (s j.succ) ≤ line s :=
      Finset.single_le_sum (f:=fun j : Fin k => mismatch (s j.castSucc) (s j.succ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact ((mismatch_zero _ _).mp (by omega)).symm.trans ih

theorem line_lower (s : Fin (k+1) → Bool) (i j : Fin (k+1)) : mismatch (s i) (s j)≤line s := by
  by_cases h : line s=0
  · rw [constant_of_line s h i,constant_of_line s h j,(mismatch_zero _ _).mpr rfl]
    exact Nat.zero_le _
  · have one : mismatch (s i) (s j) ≤ 1 := by unfold mismatch; split <;> decide
    omega

abbrev Patch (k : ℕ) := Fin (k+1) → Fin (k+1) → Bool

def energy (x : Patch k) := (∑ i, line (x i))+(∑ j, line (fun i => x i j))

def error (x : Patch k) (b : Bool) := ∑ i, mismatch (x i 0) b

/-- One terminal lies in each row. If a column is monochromatic, every
disagreeing terminal charges a distinct broken horizontal bond. Otherwise
each column contains a broken vertical bond and there are as many columns as terminals. -/
theorem round (x : Patch k) : ∃ b : Bool, error x b ≤ energy x := by
  by_cases uniform : ∃ j,∀ i, x i j=x 0 j
  · obtain ⟨j,all⟩ := uniform
    refine ⟨x 0 j,le_trans ?_ (Nat.le_add_right _ _)⟩
    exact Finset.sum_le_sum (s:=Finset.univ) (fun i _ => by rw [← all i]; exact line_lower (x i) 0 j)
  · refine ⟨false,le_trans ?_ (Nat.le_add_left _ _)⟩
    apply Finset.sum_le_sum (s:=Finset.univ)
    intro i _
    have pos : line (fun j => x j i) ≠ 0 := fun zero =>
      uniform ⟨i,fun j => constant_of_line (fun t => x t i) zero j⟩
    have one : mismatch (x i 0) false≤1 := by unfold mismatch; split <;> decide
    omega

theorem flat (b : Bool) : energy (fun _ _ => b : Patch k)=0 := by
  simp [energy,line,mismatch]

end PhysicalPnp.IsingConsensus
