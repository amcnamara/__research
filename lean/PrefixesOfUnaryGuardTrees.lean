import Std

namespace UnaryGuardPrefixes

/- Order keys have a negative depth and a position within that depth. -/
def ahead (d e : Nat) : Prop :=
  (d%2 = 0 ∧ e%2 = 1) ∨
  (d%2 = 0 ∧ e%2 = 0 ∧ d < e) ∨
  (d%2 = 1 ∧ e%2 = 1 ∧ e < d)

def beforeEq (d x e y : Nat) : Prop := ahead d e ∨ d = e ∧ x ≤ y

theorem reverseLevels (a b : Nat) : ahead (a+1) (b+1) ↔ ahead b a := by
  unfold ahead
  omega

theorem reverseBlockers {a b x y r s : Nat}
    (earlier : beforeEq (a+1) x (b+1) y)
    (sorted : a = b → x ≤ y → s ≤ r) : beforeEq b s a r := by
  rcases earlier with h|⟨h,k⟩
  · exact .inl ((reverseLevels a b).mp h)
  · have e := Nat.succ.inj h
    exact .inr ⟨e.symm, sorted e k⟩

/- A touched heavy chain with no collision forces the strict rank inequality.
   A collision of prefixes forces the original touch by profile separation. -/
theorem compatiblePrefixes {V : Type} (rank : V → Nat) (ancestor touch : V → V → Prop)
    (heavyLast : ∀ p q, touch p q → rank q ≤ rank p → ancestor p q)
    (terminal blocker chosenTerminal chosenBlocker : V)
    (first : rank terminal ≤ rank chosenTerminal)
    (last : rank chosenBlocker ≤ rank blocker)
    (traceMatch : ancestor terminal blocker → touch chosenTerminal chosenBlocker)
    (rootFirst : ancestor terminal blocker → rank blocker ≤ rank terminal)
    (allowed : ¬ancestor chosenTerminal chosenBlocker) :
    ¬ancestor terminal blocker := by
  intro hit
  exact allowed (heavyLast _ _ (traceMatch hit)
    (Nat.le_trans last (Nat.le_trans (rootFirst hit) first)))

/- Every forbidden lower-left rectangle yields one positive clause on the
   next prefix bits, even when one side is already at its end. -/
theorem prefixRectangles (E : Nat → Nat → Prop) (a b : Nat) :
    (∃ i j, E i j ∧ i ≤ a ∧ j ≤ b) ↔
    ∀ u v, (∀ i j, E i j → i ≤ u → v < j) → u+1 ≤ a ∨ v+1 ≤ b := by
  constructor
  · rintro ⟨i,j,e,p,q⟩ u v h
    by_cases f : i ≤ u
    · exact .inr (Nat.le_trans (h i j e f) q)
    · exact .inl (Nat.le_trans (Nat.lt_of_not_ge f) p)
  · intro h
    by_cases ex : ∃ i j, E i j ∧ i ≤ a ∧ j ≤ b
    · exact ex
    · have bad := h a b (fun i j e p => Nat.lt_of_not_ge
        (fun q => ex ⟨i,j,e,p,q⟩))
      omega

#print axioms reverseLevels
#print axioms reverseBlockers
#print axioms compatiblePrefixes
#print axioms prefixRectangles

end UnaryGuardPrefixes
