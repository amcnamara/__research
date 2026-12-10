import Std

namespace PrimalDualRankBlocks

abbrev Side (E : Type) := E → Bool

def other {E : Type} (s : Side E) : Side E := fun e => !(s e)

theorem other_other {E : Type} (s : Side E) : other (other s) = s := by
  funext e
  simp [other]

/-- Rank-additive cuts do not split a connected matroid component. -/
def zeroCut {E : Type} (rank : Side E → Int) (total : Int) (s : Side E) : Prop :=
  rank s + rank (other s) = total

def sameBlock {E : Type} (rank : Side E → Int) (total : Int) (e f : E) : Prop :=
  ∀ s : Side E, zeroCut rank total s → s e = s f

/-- Input equalities are finite-set additivity and the dual matroid rank formula. -/
theorem dual_zeroCut {E : Type} (size rank dual : Side E → Int) (card total : Int)
    (complement_size : ∀ s, size s + size (other s) = card)
    (dual_rank : ∀ s, dual s = size s - total + rank (other s)) (s : Side E) :
    zeroCut dual (card - total) s ↔ zeroCut rank total s := by
  unfold zeroCut
  rw [dual_rank s, dual_rank (other s), other_other]
  have h := complement_size s
  omega

/-- Each labelled edge pair has the same block membership in the two graphs. -/
theorem dual_sameBlock {E : Type} (size rank dual : Side E → Int) (card total : Int)
    (complement_size : ∀ s, size s + size (other s) = card)
    (dual_rank : ∀ s, dual s = size s - total + rank (other s)) (e f : E) :
    sameBlock dual (card - total) e f ↔ sameBlock rank total e f := by
  constructor
  · intro h s hs
    exact h s ((dual_zeroCut size rank dual card total complement_size dual_rank s).mpr hs)
  · intro h s hs
    exact h s ((dual_zeroCut size rank dual card total complement_size dual_rank s).mp hs)

#print axioms dual_zeroCut
#print axioms dual_sameBlock
end PrimalDualRankBlocks
