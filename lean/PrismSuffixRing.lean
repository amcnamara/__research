import Mathlib.Tactic

namespace PrismSuffixRing

/-- t is the number of positions on W, and m is the length of X.
    r records whether the destination pair of X is covered, including
    the direct request for m = 0. Y meets itself at its two ends. -/
def ok (m t r a b c x y w : ℕ) : Prop :=
  a+b+c ≤ 1 ∧ x ≤ m ∧ y < t+2 ∧ w ≤ t ∧
  (a = 1 → x = m ∧ r = 1) ∧ (b = 1 → y = t+2) ∧ (c = 1 → w = t) ∧
  (x > 0 → r = 1) ∧ (y > 0 → b+c = 1) ∧ (w > 0 → a+b = 1) ∧
  (y ≥ 2 → w = 0)

theorem step (m t r a b c x y w : ℕ) (ht : 0 < t)
    (h : ok m t r a b c x y w) :
    b = 0 ∧ c = 0 ∧ y = 0 ∧ a ≤ r := by
  unfold ok at h
  omega

/-- Every possible indicator on the directed ring is constant. -/
theorem ring (a : ℕ → ℕ) (p : ℕ) (h : ∀ i, i < p → a i ≤ a (i+1))
    (close : a p = a 0) : ∀ i, i ≤ p → a i = a 0 := by
  have mono : Monotone (fun i => a (min i p)) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases l : i < p
    · simpa [min_eq_left l.le, min_eq_left (show i+1 ≤ p by omega)] using h i l
    · have s : p ≤ i := by omega
      simp [min_eq_right s, min_eq_right (show p ≤ i+1 by omega)]
  intro i hi
  have u := mono hi
  have l := mono (Nat.zero_le i)
  simp only [min_self, min_eq_left hi, zero_min, close] at u l
  exact Nat.le_antisymm u l

/-- After the ring is constant the entire local condition reduces to
    the free choice of one suffix in the active case. -/
theorem choices (m t a b c x y w : ℕ) (ht : 0 < t) :
    ok m t a a b c x y w ↔
      (a=0 ∧ b=0 ∧ c=0 ∧ x=0 ∧ y=0 ∧ w=0) ∨
      (a=1 ∧ b=0 ∧ c=0 ∧ x=m ∧ y=0 ∧ w≤t) := by
  unfold ok
  omega

theorem number (p : ℕ) (sizes : Fin p → ℕ) :
    Fintype.card ((i : Fin p) → Fin (sizes i + 1)) =
    ∏ i : Fin p, (sizes i + 1) := by
  simp [Fintype.card_pi]

#print axioms step
#print axioms ring
#print axioms choices
#print axioms number
end PrismSuffixRing
