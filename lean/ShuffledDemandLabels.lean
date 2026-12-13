import Mathlib.Tactic

/-! A high event on a five-symbol edge contains three or more of its
five colors. The masks below use bit 2^i for color i, starting at zero.
Only occupied, locally legal record events are listed. -/
namespace ShuffledDemands

def flag (i : Nat) := 2 ^ i
def pairFlag (m : Nat) : List Nat := [m,31-m]

-- Five indicators and three prefix bits.
def literalBits : List Nat := [1,2,4,8,16,3,7,15].flatMap pairFlag

-- A padded pair exclusion has exactly three feasible records.
def exclusions : List Nat := (List.range 5).flatMap fun j =>
  (List.range j).flatMap fun i => [flag i,flag j,31-flag i-flag j]

-- Each of the four ternaries distinguishes X, Y and neither.
def chain : List Nat := [1,2,3].flatMap fun j =>
  (List.replicate 4 [flag j - 1, flag j,32-2*flag j]).flatten

def labels : List Nat :=
  literalBits ++ exclusions ++ chain ++ [15,16,15,16]

def large : List Nat := [7,11,13,14,19,21,22,25,26,28,15,23,27,29,30]

-- On a fixed shift there is one matched copy of each indicator,
-- and one displaced comparison with an adjacent color.
def extra (t : Nat) : List Nat := (List.range 5).flatMap fun i =>
  let a := flag i
  let b := flag ((i+t)%5)
  [a,31-a,a,b,31-a-b]

set_option maxHeartbeats 1200000 in
theorem histogram :
    large.map (fun x => labels.count x) =
      [6,1,1,1,1,1,1,1,1,6,4,1,1,1,1] := by decide

set_option maxHeartbeats 1200000 in
theorem multiplicity {x : Nat} (hx : x ∈ large) : labels.count x ≤ 6 := by
  revert x
  decide

set_option maxHeartbeats 1200000 in
theorem switch {x t : Nat} (hx : x ∈ large) (ht : t ∈ [1,4]) :
    (extra t).count x ≤ 1 := by
  have check : ∀ u ∈ large, ∀ v ∈ [1,4], (extra v).count u ≤ 1 := by decide
  exact check x hx t ht

theorem duplicated {x y t : Nat} (hx : x ∈ large) (hy : y ∈ large) (ht : t ∈ [1,4]) :
    labels.count x + labels.count y + (extra t).count x ≤ 13 := by
  have h₁ := multiplicity hx
  have h₂ := multiplicity hy
  have := switch hx ht
  omega

#print axioms histogram
#print axioms duplicated

end ShuffledDemands
