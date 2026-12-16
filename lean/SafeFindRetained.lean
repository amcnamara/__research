import SafeFindBinary

/-! The word actually returned survives every ban in the actual
last state. A second search for a fresh word could lose this property. -/
namespace SafeFind.Trace

variable {S D : Schedule} {p : Source} {h : History} {i : ℕ} {x : Word} {rule : Rule}

theorem retained_move (pos : 0<S p.1) (ok : Legal p.1 h)
    (mem : x ∈ (move S D rule p h).2) : OpenAt p.1 h x := by
  unfold move act at mem
  split at mem
  · contradiction
  unfold issue arrange at mem
  dsimp only at mem
  split at mem
  · rename_i done
    exact (terminal_complete ok.1 (fun e => (column_iff pos ok.1 e).mpr)
      (List.isEmpty_iff.mp done) x).mp
      (List.mem_filter.mp (List.mem_of_mem_take mem)).1
  split at mem
  · contradiction
  rename_i scarce
  have inside : (short (S p.1) (report p.1 (S p.1) h)).headD spareBatch ∈
      short (S p.1) (report p.1 (S p.1) h) := by
    revert scarce
    cases short (S p.1) (report p.1 (S p.1) h) <;> simp
  unfold inspect at mem
  dsimp only at mem
  split at mem
  · contradiction
  exact (((complete_short pos ok.1 inside).2 x).mp
    (List.mem_filter.mp (List.mem_of_mem_take mem)).1).1

theorem retained (pos : 0<S p.1)
    (mem : x ∈ (run S D rule p i).2.2) :
    Target p (run S D rule p i).2.1 x := by
  refine ⟨?_,(invariant pos D rule i).checked.2 _ mem⟩
  induction i with
  | zero => contradiction
  | succ i ih =>
    rw [run_succ,step] at mem ⊢
    dsimp only at mem ⊢
    split at mem
    · rename_i openState
      rw [if_pos openState,record]
      unfold record at mem
      split at mem
      · rename_i closes
        rw [if_pos closes]
        exact retained_move pos (invariant pos D rule i).legal mem
      · contradiction
    · rename_i closed
      rw [if_neg closed]
      exact ih mem

#print axioms retained
end SafeFind.Trace
