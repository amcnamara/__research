import Std.Tactic

namespace FiveHallVotes

abbrev Bit := Option Bool

/-- Replacing a known vote by no vote only erases information. -/
def weaker (x y : Bit) := ∀ b, y = some b → x = some b

def votes (a b c : Bit) (t : Bool) :=
  (a = some t ∧ b = some t) ∨ (a = some t ∧ c = some t) ∨
    (b = some t ∧ c = some t)

theorem persistent {a b c x y z : Bit} (ax : weaker a x) (by' : weaker b y)
    (cz : weaker c z) {t : Bool} (h : votes x y z t) : votes a b c t := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨ax _ h₁, by' _ h₂⟩
  · exact Or.inr (Or.inl ⟨ax _ h₁, cz _ h₂⟩)
  · exact Or.inr (Or.inr ⟨by' _ h₁, cz _ h₂⟩)

theorem unique {a b c : Bit} {t u : Bool}
    (h : votes a b c t) (k : votes a b c u) : t = u := by
  unfold votes at *
  rcases h with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩ <;>
    rcases k with ⟨ka,kb⟩ | ⟨ka,kc⟩ | ⟨kb,kc⟩
  all_goals first
    | exact Option.some.inj (ha.symm.trans ka)
    | exact Option.some.inj (hb.symm.trans kb)
    | exact Option.some.inj (hc.symm.trans kc)

/-- Relabel the two voting variables as the first two axes. Allow
the third free variable to affect the third vote arbitrarily. -/
theorem two (t : Bool) (third : Bool → Bit) :
    ∃ x y : Bool × Bool × Bool, x ≠ y ∧
      votes (some x.1) (some x.2.1) (third x.2.2) t ∧
      votes (some y.1) (some y.2.1) (third y.2.2) t := by
  exact ⟨(t,t,false), (t,t,true), by simp,
    Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩

/-- Every step deletes a required cell in a fixed block, dropping its
price by at most one. Keep the other blocks fixed throughout. -/
inductive Losses {X : Type} (step : X → X → Prop) : X → X → Nat → Prop where
  | done (x) : Losses step x x 0
  | more {x y z n} : step x y → Losses step y z n → Losses step x z (n+1)

/-- The block must give way within the specified number of fresh
losses, even while it has an available report. -/
theorem leave {X : Type} (price height : X → Nat) (here : X → Prop)
    (step : X → X → Prop) (tail : Nat)
    (floor : ∀ x, tail ≤ height x)
    (move : ∀ x, here x → ∃ y, step x y ∧ price x ≤ price y+1 ∧ height y < height x)
    (n : Nat) (x : X) (budget : height x ≤ tail+n) (gap : height x < tail+price x) :
    ∃ y m, Losses step x y m ∧ m ≤ n ∧ 0 < price y ∧ ¬ here y := by
  induction n generalizing x with
  | zero =>
    have cannot (a : here x) : False := by
      obtain ⟨y, _, _, drop⟩ := move x a
      have := floor y
      omega
    exact ⟨x, 0, .done x, Nat.le_refl _, by have := floor x; omega, cannot⟩
  | succ n ih =>
    by_cases active : here x
    · obtain ⟨z, one, bound, drop⟩ := move x active
      obtain ⟨y, m, path, k, h, exit⟩ := ih z (by omega) (by omega)
      exact ⟨y, m+1, .more one path, by omega, h, exit⟩
    · exact ⟨x, 0, .done x, Nat.zero_le _, by have := floor x; omega, active⟩

#print axioms persistent
#print axioms unique
#print axioms two
#print axioms leave

end FiveHallVotes
