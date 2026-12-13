/-!
For one last active permission, the interior points at the floor
force equality of an entire two-by-two rectangle after deletion.
The local game separately supplies the equality hypotheses here.
-/
namespace OneHallSwitchAtFourIntersections

variable {W : Type}

/-- AP, AQ, BP, BQ are the four reports at the two undisputed columns.
AR is the fifth bounded report. No report at BR is constrained here. -/
theorem rectangle (ap aq ar bp bq : W)
    (pattern : (ap = bp ∧ aq = bq ∧ (ap = aq ∨ bp = bq)) ∨
               (bp = bq ∧ ap = ar ∧ aq = ar ∧ (ap = bp ∨ aq = bq))) :
    ap = aq ∧ ap = bp ∧ ap = bq := by
  rcases pattern with ⟨ab, cd, step⟩ | ⟨ab, cd, ef, step⟩
  · have e : ap = aq := step.elim id (fun k => ab.trans (k.trans cd.symm))
    exact ⟨e, ab, e.trans cd⟩
  · have e := cd.trans ef.symm
    have f : ap = bp := step.elim id (fun k => e.trans (k.trans ab.symm))
    exact ⟨e, f, f.trans ab⟩

/-- A single upper floor point reporting the switch forces a lower
floor point, since that report is unavailable after deletion. -/
theorem inherited {k high low : Nat} (new : Option W)
    (present : new ≠ none) (lo : k ≤ low) (hi : high = k + 1)
    (change : new ≠ none → low + 1 ≤ high) :
    low = k := by
  apply Nat.le_antisymm _ lo
  subst high
  exact Nat.le_of_succ_le_succ (change present)

#print axioms rectangle
#print axioms inherited
end OneHallSwitchAtFourIntersections
