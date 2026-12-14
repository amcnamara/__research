/- The event has been intersected with each clause and the denominator cleared.
Only three additional names are needed per inequality. No joint law on the
whole chain is used. -/
namespace PositivePrintedSelector

inductive Tail : Nat → List Nat → Prop where
  | last {z c d : Nat} (h : z ≤ c + d) : Tail z [c,d]
  | step {z c w : Nat} {cs : List Nat} (h : z ≤ c + w) (next : Tail w cs) :
      Tail z (c :: cs)

theorem tailMass {z : Nat} {cs : List Nat} (h : Tail z cs) : z ≤ cs.sum := by
  induction h with
  | last e => simpa using e
  | step e _ ih => exact Nat.le_trans e (Nat.add_le_add_left ih _)

theorem selectorMass {m a b z : Nat} {cs : List Nat}
    (first : m ≤ a + b + z) (rest : Tail z cs) : m ≤ (a :: b :: cs).sum := by
  simpa only [List.sum_cons, Nat.add_assoc] using Nat.le_trans first
    (Nat.add_le_add_left (tailMass rest) (a + b))

private theorem positiveEntry {cs : List Nat} (p : 0 < cs.sum) :
    ∃ x ∈ cs, 0 < x := by
  induction cs with
  | nil => exact False.elim (Nat.lt_irrefl 0 p)
  | cons x xs ih =>
    cases x with
    | succ y => exact ⟨y+1, List.mem_cons_self, Nat.succ_pos y⟩
    | zero =>
      obtain ⟨x,h,e⟩ := ih (Nat.zero_add xs.sum ▸ (show 0 < 0 + xs.sum from p))
      exact ⟨x,List.mem_cons_of_mem 0 h,e⟩

theorem extension {m a b z : Nat} {cs : List Nat} (live : 0 < m)
    (first : m ≤ a + b + z) (rest : Tail z cs) :
    ∃ x ∈ (a :: b :: cs), 0 < x :=
  positiveEntry (Nat.lt_of_lt_of_le live (selectorMass first rest))

#print axioms PositivePrintedSelector.tailMass
#print axioms PositivePrintedSelector.selectorMass
#print axioms PositivePrintedSelector.extension
end PositivePrintedSelector
