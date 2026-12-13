import Std

namespace WatchedHallNames

/-- A vertical comparison of heights h ≥ l. A selector that pays a strict
    level for every different whole word must agree on any projected names
    when both levels agree. Overfull words and arbitrary returns are allowed. -/
theorem equalProjection {W T : Type} [DecidableEq W] {h l : Nat} {x y : W}
    (fall : x ≠ y → l < h) (tie : h = l) (extract : W → T) :
    extract x = extract y := by
  if same : x = y then exact congrArg extract same
  else exact False.elim ((Nat.ne_of_lt (fall same)) tie.symm)

/-- Profiles are counts of watched designated rows, the remaining row,
    the punctured column and the remaining columns. The six hypotheses
    are separate finite tests. Monotonicity uses simultaneous permutations
    in both blocks, preserving the designated row set and column. -/
theorem classify (possible : Nat → Nat → Nat → Nat → Prop)
    (weaken : ∀ {d a c e D A C E : Nat},
      d ≤ D → a ≤ A → c ≤ C → e ≤ E →
      possible D A C E → possible d a c e)
    (bad₄ : ¬possible 3 0 0 1)
    (bad₅ : ¬possible 2 0 1 2)
    (ok₁ : possible 1 1 1 3)
    (ok₂ : possible 2 1 0 3)
    (ok₃ : possible 2 1 1 1)
    (ok₄ : possible 3 1 1 0)
    (d a c e : Nat) (hd : d ≤ 3) (ha : a ≤ 1) (hc : c ≤ 1) (he : e ≤ 3) :
    possible d a c e ↔ ¬((d = 3 ∧ 1 ≤ e) ∨ (2 ≤ d ∧ c = 1 ∧ 2 ≤ e)) := by
  constructor
  · intro p bad
    rcases bad with ⟨rfl, h⟩ | ⟨h, rfl, h'⟩
    · exact bad₄ (weaken (by decide) (Nat.zero_le _) (Nat.zero_le _) h p)
    · exact bad₅ (weaken h (Nat.zero_le _) (by decide) h' p)
  · intro good
    by_cases d1 : d ≤ 1
    · exact weaken d1 ha hc he ok₁
    by_cases e0 : e = 0
    · exact weaken hd ha hc (by omega) ok₄
    by_cases c0 : c = 0
    · exact weaken (by omega) ha (by omega) he ok₂
    exact weaken (by omega) ha hc (by omega) ok₃

/-- The smallest obstruction in the finite relaxation, contingent on the
    classified test, observes four bits. -/
theorem minimum (d a c e : Nat)
    (bad : (d = 3 ∧ 1 ≤ e) ∨ (2 ≤ d ∧ c = 1 ∧ 2 ≤ e)) :
    4 ≤ d + a + c + e ∧ (d+a+c+e=4 → d=3 ∧ a=0 ∧ c=0 ∧ e=1) := by
  omega

#print axioms equalProjection
#print axioms classify
#print axioms minimum
end WatchedHallNames
