namespace RigidSiteSlope

/-- Difference of the two extrema in the positive orientation. -/
def slope (k d h : Int) : Int := if h < k then 2 else if h < k+d then 1 else 0

theorem slopeValues (k d h : Int) (hd : 0 ≤ d) :
    (slope k d h = 2 ↔ h < k) ∧ (slope k d h = 0 ↔ k+d ≤ h) := by
  unfold slope
  split <;> try split
  all_goals omega

theorem unitJump (k d x y : Int) (hd : 0 ≤ d)
    (step : x-1 ≤ y ∧ y ≤ x+1)
    (jump : slope k d x - slope k d y = 2 ∨ slope k d y - slope k d x = 2) :
    d = 0 ∧ ((x = k-1 ∧ y = k) ∨ (x = k ∧ y = k-1)) := by
  unfold slope at jump
  split at jump <;> repeat first | split at jump | omega

theorem crossing (k : Int) (f : Nat → Int) (n : Nat)
    (unit : ∀ j, j < n → f j - 1 ≤ f (j+1) ∧ f (j+1) ≤ f j + 1)
    (ends : (f 0 < k ∧ k ≤ f n) ∨ (f n < k ∧ k ≤ f 0)) :
    ∃ j, j < n ∧ ((f j = k-1 ∧ f (j+1) = k) ∨ (f j = k ∧ f (j+1) = k-1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases cut : (f 0 < k ∧ k ≤ f n) ∨ (f n < k ∧ k ≤ f 0)
    · obtain ⟨j, hj, step⟩ := ih (fun i g => unit i (by omega)) cut
      exact ⟨j, by omega, step⟩
    · have last := unit n (by omega)
      exact ⟨n, by omega, by omega⟩

theorem rigidCrossing (k : Int) (f : Nat → Int) (n : Nat)
    (unit : ∀ j, j < n → f j - 1 ≤ f (j+1) ∧ f (j+1) ≤ f j + 1)
    (total : f 0 + f n = 2*k-1) :
    ∃ j, j < n ∧ ((f j = k-1 ∧ f (j+1) = k) ∨ (f j = k ∧ f (j+1) = k-1)) :=
  crossing k f n unit (by omega)

/-- At the two endpoints of a crossing, a second flip that changes
    h by u has this ordered pair of effects. -/
theorem reveal (k u : Int) (h : -1 ≤ u ∧ u ≤ 1) :
    (slope k 0 (k-1+u) - slope k 0 (k-1),
     slope k 0 (k+u) - slope k 0 k) =
    (if u = 1 then -2 else 0, if u = -1 then 2 else 0) := by
  have hu : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  have lo : slope k 0 (k-1) = 2 := (slopeValues k 0 (k-1) (by decide)).1.mpr (by omega)
  have hi : slope k 0 k = 0 := (slopeValues k 0 k (by decide)).2.mpr (by omega)
  rcases hu with rfl | rfl | rfl
  · have a : slope k 0 (k-1 + -1) = 2 :=
      (slopeValues k 0 _ (by decide)).1.mpr (by omega)
    rw [a, lo, hi, show k + -1 = k-1 by omega, lo]
    decide
  · simp [lo, hi]
  · have a : slope k 0 (k+1) = 0 := (slopeValues k 0 _ (by decide)).2.mpr (by omega)
    rw [a, lo, hi, show k-1 + 1 = k by omega, hi]
    decide

theorem budget (n L : Nat) (hn : 12 ≤ n) (hl : 2*n ≤ L) :
    (n+12)*n < 2*(L+1)^2 := by
  have h := Nat.mul_le_mul (show n+12 ≤ L+1 by omega) (show n ≤ L+1 by omega)
  have pos : 0 < (L+1)*(L+1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.pow_two]
  omega

#print axioms slopeValues
#print axioms unitJump
#print axioms crossing
#print axioms rigidCrossing
#print axioms reveal
#print axioms budget

end RigidSiteSlope
