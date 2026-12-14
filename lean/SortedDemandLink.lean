import Std

namespace SortedDemandLink

/-- With lo forced ones and only hi possible, guessing the next
   bit at either extreme selects a single remaining weight. -/
theorem endpoints (lo h hi : Nat) (a : lo ≤ h) (b : h ≤ hi) (u : lo < hi) :
    ((¬ lo < h) ↔ h = lo) ∧ (hi - 1 < h ↔ h = hi) := by omega

/-- The arithmetic of failed literals. The packet proof separately
   shows that each incorrect completed weight unit-refutes. -/
theorem step (lo h hi : Nat) (a : lo ≤ h) (b : h ≤ hi) (u : lo < hi) :
    (lo ≠ h ∧ lo+1 ≤ h ∧ h ≤ hi ∧ hi-(lo+1)+1 = hi-lo) ∨
    (hi ≠ h ∧ lo ≤ h ∧ h ≤ hi-1 ∧ (hi-1)-lo+1 = hi-lo) := by omega

theorem failures (h q : Nat) (a : h < q) :
    h + (q-1-h) = q-1 := by omega

/-- A stopping set is certified at the surviving assignment. For a
    member forced by an old clause, another member of that set must
    occur in the same clause. Unit propagation would need it earlier. -/
theorem newReasons {I V : Type}
    (owner : V → Option I) (first : I → V) (whenKnown reason : V → Nat)
    (old : Nat) (occurs : Nat → V → Prop)
    (owned : ∀ i, owner (first i) = some i)
    (earliest : ∀ i u, owner u = some i → whenKnown (first i) ≤ whenKnown u)
    (stop : ∀ i, reason (first i) < old →
      ∃ u, owner u = some i ∧ u ≠ first i ∧ occurs (reason (first i)) u)
    (unit : ∀ i u, occurs (reason (first i)) u → u ≠ first i →
      whenKnown u < whenKnown (first i))
    (once : ∀ i j, reason (first i) = reason (first j) → first i = first j) :
    (∀ i, old ≤ reason (first i)) ∧
      (∀ i j, reason (first i) = reason (first j) → i = j) := by
  constructor
  · intro i
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨u,hu,hd,ho⟩ := stop i h
    exact Nat.not_lt_of_ge (earliest i u hu) (unit i u ho hd)
  · intro i j he
    have h := owned i
    rw [once i j he, owned j] at h
    exact (Option.some.inj h).symm

#print axioms endpoints
#print axioms step
#print axioms failures
#print axioms newReasons
end SortedDemandLink
