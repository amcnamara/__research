import Std

namespace PrismResidualCuts

def clippedSum (cap : Nat) (xs : List Nat) : Nat :=
  (xs.map fun v => min cap v).sum

theorem clip_bounds (cap : Nat) (xs : List Nat) :
    min cap xs.sum ≤ clippedSum cap xs ∧ clippedSum cap xs ≤ xs.sum := by
  induction xs with
  | nil => simp [clippedSum]
  | cons a tail ih =>
    change min cap (a + tail.sum) ≤ min cap a + clippedSum cap tail ∧
           min cap a + clippedSum cap tail ≤ a + tail.sum
    omega

/-- The outgoing residual capacities sum to the cut price less the flow.
The empty ideal gives the external bound on the value of the flow. -/
theorem illegal_or_clipped (cap flow positive cut : Nat) (xs : List Nat)
    (balance : xs.sum + flow = cut) (feasible : flow ≤ positive)
    (bad : positive + cap ≤ cut ∨ clippedSum cap xs ≠ xs.sum) :
    cap ≤ clippedSum cap xs := by
  have h := clip_bounds cap xs
  omega

def crosses (u v : Bool) : Nat := if u && !v then 1 else 0

theorem single_arc (u v s t : Bool) :
    crosses (u && s) (v && t) + crosses (u || s) (v || t) ≤
      crosses u v + crosses s t := by
  cases u <;> cases v <;> cases s <;> cases t <;> decide

def price {α : Type} (edges : List (α × α × Nat)) (x : α → Bool) : Nat :=
  (edges.map fun (u,v,c) => c * crosses (x u) (x v)).sum

theorem directed_cut {α : Type} (edges : List (α × α × Nat)) (x y : α → Bool) :
    price edges (fun i => x i && y i) + price edges (fun i => x i || y i) ≤
      price edges x + price edges y := by
  induction edges with
  | nil => exact Nat.le_refl 0
  | cons p edges ih =>
    obtain ⟨u, v, c⟩ := p
    have h := Nat.mul_le_mul_left c (single_arc (x u) (x v) (y u) (y v))
    rw [Nat.mul_add, Nat.mul_add] at h
    simp only [price, List.map_cons, List.sum_cons] at ih ⊢
    omega

#print axioms clip_bounds
#print axioms illegal_or_clipped
#print axioms single_arc
#print axioms directed_cut
end PrismResidualCuts
