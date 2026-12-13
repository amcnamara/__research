import Std.Tactic

namespace TwoFurtherHallSwitches

/-- The local lower bound quantifies over all choices of names on X. The
   companion can influence those choices. If the tagged block never yields
   while feasible, its local heights can be shifted by the whole level at
   the companion-only point. Otherwise, erasing the companion gives a
   second change. Here below x y means that x is a restriction of y. -/
theorem two_changes {S X W : Type}
    (below : S → S → Prop) (point : X → S) (peak : X → Prop)
    (report : S → W) (level : S → Nat) (here : W → Prop)
    (legal : X → W → Prop) (alone : S) (price : Nat)
    (local_min : ∀ (w : X → W) (h : X → Nat),
      (∀ x, legal x (w x)) → (∀ x, 1 ≤ h x) →
      (∀ x y, below (point x) (point y) →
        h x ≤ h y ∧ (w x ≠ w y → h x < h y)) →
      ∃ i, peak i ∧ price ≤ h i)
    (step : ∀ a b, below a b →
      level a ≤ level b ∧ (report a ≠ report b → level a < level b))
    (cover : ∀ x, ∃ i, peak i ∧ below (point x) (point i))
    (start : ∀ i, peak i → here (report (point i)))
    (allowed : ∀ x, here (report (point x)) → legal x (report (point x)))
    (tail : ∀ x, below alone (point x))
    (other : ¬ here (report alone))
    (erase : ∀ x, ∃ r, below r (point x) ∧ here (report r))
    (cap : ∀ i, peak i → level (point i) < price + level alone) :
    ∃ i x r, peak i ∧ below (point x) (point i) ∧ below r (point x) ∧
      here (report (point i)) ∧ ¬ here (report (point x)) ∧ here (report r) := by
  classical
  by_cases persists : ∀ x, here (report (point x))
  · have above (x : X) : level alone < level (point x) := by
      apply (step alone (point x) (tail x)).2
      intro eq
      exact other (eq.symm ▸ persists x)
    let shifted := fun x => level (point x) - level alone
    have positive (x : X) : 1 ≤ shifted x := by
      unfold shifted
      have := above x
      omega
    have transfer (x y : X) (h : below (point x) (point y)) :
        shifted x ≤ shifted y ∧
        (report (point x) ≠ report (point y) → shifted x < shifted y) := by
      have pair := step _ _ h
      unfold shifted
      refine ⟨Nat.sub_le_sub_right pair.1 _, ?_⟩
      intro diff
      have := pair.2 diff
      have := above x
      omega
    obtain ⟨i, hi, expensive⟩ := local_min (fun x => report (point x)) shifted
      (fun x => allowed x (persists x)) positive transfer
    have := cap i hi
    have := above i
    unfold shifted at expensive
    omega
  · obtain ⟨x, away⟩ := Classical.not_forall.mp persists
    obtain ⟨i, hi, hxi⟩ := cover x
    obtain ⟨r, hr, back⟩ := erase x
    exact ⟨i, x, r, hi, hxi, hr, start i hi, away, back⟩

#print axioms two_changes

end TwoFurtherHallSwitches
