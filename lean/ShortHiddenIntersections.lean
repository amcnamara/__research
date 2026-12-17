import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Short unsigned directions at a cut. A true index on the opposite
side of either type of remaining clause must occur in the public set. -/
namespace ShortHidden
noncomputable section

open Finset Submodule Module

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq k]
abbrev Row (k I : Type*) := I → k

def sites (x : Row k I) := univ.filter fun i => x i ≠ 0
def short (W : Submodule k (Row k I)) : Set (Row k I) :=
  {x | x ∈ W ∧ (sites x).card ≤ 2}
def watch (W : Submodule k (Row k I)) : Finset I := by
  classical
  exact univ.filter fun i => ∃ x ∈ short W, x i ≠ 0

theorem budget (W : Submodule k (Row k I)) :
    (watch W).card ≤ 2 * finrank k W := by
  classical
  obtain ⟨t, ht, hcard, hspan, _⟩ := exists_finset_span_eq_linearIndepOn k (short W)
  have hle : span k (short W) ≤ W := span_le.mpr fun x hx => hx.1
  have sub : watch W ⊆ t.biUnion sites := by
    intro i hi
    obtain ⟨_, x, hx, hne⟩ := mem_filter.mp hi
    by_contra hn
    have ker : span k (short W) ≤ LinearMap.ker (LinearMap.proj i) := by
      rw [← hspan]
      apply span_le.mpr
      intro y hy
      change y i = 0
      by_contra h0
      exact hn (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨mem_univ _, h0⟩⟩)
    exact hne (ker (subset_span hx))
  calc
    _ ≤ (t.biUnion sites).card := card_le_card sub
    _ ≤ ∑ x ∈ t, (sites x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ t, 2 := sum_le_sum fun x hx => (ht hx).2
    _ = 2 * finrank k (span k (short W)) := by simp [hcard, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)

variable {P Q : Submodule k (Row k I)} {x y : Row k I} {i : I}

theorem one (p : x ∈ P) (q : x ∈ Q) (small : (sites x).card ≤ 2)
    (live : x i ≠ 0) : i ∈ watch (P ⊓ Q) := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, x, ⟨⟨p, q⟩, small⟩, live⟩

theorem two (active : x + y ∈ P) (q : x ∈ Q) (other : y ∈ P ∨ y ∈ Q)
    (small : (sites x).card ≤ 2) (pair : (sites (x + y)).card ≤ 2)
    (live : x i ≠ 0) (livePair : (x + y) i ≠ 0) : i ∈ watch (P ⊓ Q) := by
  rcases other with h | h
  · exact one (by simpa using P.sub_mem active h) q small live
  · exact one active (Q.add_mem q h) pair livePair

#print axioms budget
#print axioms one
#print axioms two
end
end ShortHidden
