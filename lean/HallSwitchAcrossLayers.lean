import Std.Tactic

namespace HallSwitchAcrossLayers

/-- Comparisons charge every change. The heights need only be labels. -/
structure Point (W : Type) where
  level : Nat
  word : Option W

variable {W : Type}

def step (u v : Point W) :=
  v.level ≤ u.level ∧ (u.word ≠ v.word → v.level < u.level)

theorem hold {u v : Point W} {h : Nat} (s : step u v)
    (upper : u.level ≤ h) (lower : h ≤ v.level) :
    u.word = v.word := by
  apply Classical.byContradiction
  intro diff
  have := s.2 diff
  omega

/-- When the paid terminal uses the switch, its ordinary word can
    be recovered by deletion if the disabled test is high. -/
theorem off {u v t : Point W} {h : Nat} (s : step u v)
    (down : step v t) (cap : u.level ≤ h+1) (hit : u.word = none)
    (absent : v.word ≠ none) (high : h ≤ t.level) :
    v.word = t.word := by
  have loss := s.2 (by intro e; exact absent (e.symm.trans hit))
  exact hold down (by omega : v.level ≤ h) high

/-- Apply this once to a paid terminal and once to the mixed
    earlier meet. Equality in the enabled layer is supplied by
    the ordinary virtual-answer argument. -/
theorem splice {u v ton toff : Point W} {h : Nat}
    (s : step u v) (through : step u ton) (down : step v toff)
    (cap : u.level ≤ h+1) (absent : v.word ≠ none)
    (highOn : h+1 ≤ ton.level) (highOff : h ≤ toff.level) :
    u.word.or v.word = ton.word.or toff.word := by
  have eq := hold through cap highOn
  cases e : u.word with
  | none =>
      have low := off s down cap e absent highOff
      simp [← eq, e, low]
  | some w => simp [← eq, e]

/-- Two paid extensions of one test enforce different
    ordinary labels even when their switch reports coincide. -/
theorem incompatible {x y : W} (different : x ≠ y)
    (a b : Option W) (ha : a = none ∨ a = some x)
    (hb : b = none ∨ b = some y)
    (p q : W) (px : some p = a ∨ p = x)
    (qy : some q = b ∨ q = y) : p ≠ q := by
  have force {u v : W} {c : Option W}
      (hc : c = none ∨ c = some v) (hu : some u = c ∨ u = v) : u = v := by
    rcases hu with h | h
    · rcases hc with g | g
      · exact False.elim (by cases h.trans g)
      · exact Option.some.inj (h.trans g)
    · exact h
  rw [force ha px, force hb qy]
  exact different

#print axioms hold
#print axioms off
#print axioms splice
#print axioms incompatible
end HallSwitchAcrossLayers
