import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A comparison along two edges of an experiment. The two leaf weights
are probabilities including any public coins. They need not be positive.
Every internal node costs one more probe. Truncate before paying whenever
the intermediate law has more than twice the initial law's prefix mass. -/

namespace PrivateActivationOwners

inductive Tree where
  | endpt (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
  | ask (left right : Tree)

namespace Tree

def P : Tree → ℝ
  | .endpt p _ _ _ => p
  | .ask a b => a.P + b.P

def Q : Tree → ℝ
  | .endpt _ q _ _ => q
  | .ask a b => a.Q + b.Q

def full : Tree → ℝ
  | .endpt .. => 0
  | .ask a b => P (.ask a b) + a.full + b.full

noncomputable def stopped : Tree → ℝ
  | .endpt .. => 0
  | .ask a b =>
    if 2 * P (.ask a b) < Q (.ask a b) then 0
    else Q (.ask a b) + a.stopped + b.stopped

/-- Mass of the disjoint union of first-abort subtrees under any specified measure. -/
noncomputable def aborted (law : Tree → ℝ) : Tree → ℝ
  | .endpt .. => 0
  | .ask a b =>
    if 2 * P (.ask a b) < Q (.ask a b) then law (.ask a b)
    else aborted law a + aborted law b

theorem nonneg (t : Tree) : 0 ≤ t.P ∧ 0 ≤ t.full := by
  induction t with
  | endpt p q hp hq => exact ⟨hp, le_rfl⟩
  | ask a b ha hb =>
    simp only [full, P]
    constructor <;> linarith

theorem stoppedCost (t : Tree) : t.stopped ≤ 2 * t.full := by
  induction t with
  | endpt => simp [stopped, full]
  | ask a b ha hb =>
    rw [stopped]
    split
    · exact mul_nonneg (by norm_num) (nonneg _).2
    · rw [full]
      linarith

theorem abortedMass (t : Tree) : 2 * t.aborted P ≤ t.aborted Q := by
  induction t with
  | endpt => simp [aborted]
  | ask a b ha hb =>
    simp only [aborted]
    split <;> linarith

/-- The three masses x,y,z refer to the event of interest on ordinary
(non-aborted) leaves. xAll may include aborted leaves too. -/
theorem twoEdges (t : Tree) (xAll x y z d : ℝ)
    (lost : xAll ≤ x + t.aborted P)
    (first : t.aborted Q ≤ t.aborted P + d)
    (kept : x ≤ y + d)
    (second : y ≤ z + 2 * d) : xAll ≤ z + 4 * d := by
  linarith [abortedMass t]

end Tree

/-- Here R is the ordinary worst-case query threshold and c the
cost at the chosen endpoint. The TV inputs come from outside Lean. -/
theorem endpoint (R c d bias : ℝ)
    (hR : 0 ≤ R) (hb : 0 ≤ bias)
    (gap : bias ≤ 4 * d) (hTV : d ^ 2 * R ≤ 6000 * c) :
    bias ^ 2 * R ≤ 96000 * c := by
  have hs : bias ^ 2 ≤ 16 * d ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr gap) (show 0 ≤ 4 * d + bias by linarith)]
  linarith [mul_le_mul_of_nonneg_right hs hR]

#print axioms PrivateActivationOwners.Tree.nonneg
#print axioms PrivateActivationOwners.Tree.stoppedCost
#print axioms PrivateActivationOwners.Tree.abortedMass
#print axioms PrivateActivationOwners.Tree.twoEdges
#print axioms PrivateActivationOwners.endpoint

end PrivateActivationOwners
