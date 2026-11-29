import Std.Tactic

/-! Charge each globally discarded pivot once when an entire old star may fail its
empirical test. All costs have been multiplied by a common denominator. -/
namespace GlobalCompactDeletionBudget

structure Block where
  trusted : Bool
  target : Nat
  kept : List Nat
  removed : List Nat

def Certified (b : Block) (count cap error : Nat) : Prop :=
  b.kept.length + b.removed.length = count ∧
  b.target ≤ cap * count ∧
  (∀ z ∈ b.removed, z ≤ cap) ∧
  (if b.trusted then b.target ≤ b.kept.sum + b.removed.sum + error else b.kept = [])

private theorem sumCap (xs : List Nat) (cap : Nat) (bound : ∀ z ∈ xs, z ≤ cap) :
    xs.sum ≤ cap * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bound x (List.mem_cons_self ..)
    have rest := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem singleBlock (b : Block) (count cap error : Nat)
    (hb : Certified b count cap error) :
    b.target ≤ b.kept.sum + (if b.trusted then error else 0) + cap * b.removed.length := by
  rcases hb with ⟨size, bounded, each, test⟩
  cases ht : b.trusted with
  | false =>
    simp [ht] at test ⊢
    rw [test] at size ⊢
    simpa [← size] using bounded
  | true =>
    simp [ht] at test ⊢
    have lost := sumCap b.removed cap each
    omega

/-- Trusted stars pay their sampling tolerance and each missing candidate pays its
range. A completely discarded untrusted star needs no further sampling allowance. -/
theorem globalLoss (stars : List Block) (count cap error : Nat)
    (certified : ∀ b ∈ stars, Certified b count cap error) :
    (stars.map Block.target).sum ≤ (stars.map (fun b => b.kept.sum)).sum +
      (stars.map (fun b => if b.trusted then error else 0)).sum +
      cap * (stars.flatMap Block.removed).length := by
  induction stars with
  | nil => simp
  | cons b bs ih =>
    have first := singleBlock b count cap error (certified b (List.mem_cons_self ..))
    have rest := ih (fun z hz => certified z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append, Nat.mul_add]
    omega

/-- The ordered pairs at an overloaded clone pay for every incident candidate at
weight one over the cap, even if the whole overloaded site is removed. -/
theorem overloadCharge (cap occupancy : Nat) (excess : cap < occupancy) :
    cap * occupancy ≤ occupancy * (occupancy-1) := by
  rw [Nat.mul_comm cap occupancy]
  exact Nat.mul_le_mul_left occupancy (by omega)

end GlobalCompactDeletionBudget
