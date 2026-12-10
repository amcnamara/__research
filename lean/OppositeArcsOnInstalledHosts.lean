import Std.Tactic

namespace OppositeArcs

inductive Reach {V : Type} (G : V → V → Prop) (s : V) : V → Prop where
  | start : Reach G s s
  | step {a b} : Reach G s a → G a b → Reach G s b

theorem trans {G : V → V → Prop} {a b c : V} (p : Reach G a b) (q : Reach G b c) :
    Reach G a c := by
  induction q with
  | start => exact p
  | step _ edge ih => exact .step ih edge

def addPair (G : V → V → Prop) (u v : V) (p q : Prop) (a b : V) : Prop :=
  G a b ∨ (a = u ∧ b = v ∧ p) ∨ (a = v ∧ b = u ∧ q)

theorem keep {G : V → V → Prop} {s t u v : V} {p q : Prop} (h : Reach G s t) :
    Reach (addPair G u v p q) s t := by
  induction h with
  | start => exact .start
  | step _ e ih => exact .step ih (Or.inl e)

/-- With all other directed edges fixed, arbitrary repeated visits to the endpoints
    add precisely the paths obtainable using either extra orientation once. -/
theorem pair_reach (G : V → V → Prop) (s t u v : V) (p q : Prop) :
    Reach (addPair G u v p q) s t ↔
      Reach G s t ∨ (p ∧ Reach G s u ∧ Reach G v t) ∨ (q ∧ Reach G s v ∧ Reach G u t) := by
  constructor
  · intro h
    induction h with
    | start => exact Or.inl .start
    | @step a b _ edge ih =>
      rcases edge with e | ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hq⟩
      · rcases ih with plain | ⟨hp, su, va⟩ | ⟨hq, sv, ua⟩
        · exact Or.inl (.step plain e)
        · exact Or.inr (Or.inl ⟨hp, su, .step va e⟩)
        · exact Or.inr (Or.inr ⟨hq, sv, .step ua e⟩)
      · rcases ih with plain | ⟨_, su, _⟩ | ⟨_, sv, _⟩
        · exact Or.inr (Or.inl ⟨hp, plain, .start⟩)
        · exact Or.inr (Or.inl ⟨hp, su, .start⟩)
        · exact Or.inl sv
      · rcases ih with plain | ⟨_, su, _⟩ | ⟨_, sv, _⟩
        · exact Or.inr (Or.inr ⟨hq, plain, .start⟩)
        · exact Or.inl su
        · exact Or.inr (Or.inr ⟨hq, sv, .start⟩)
  · rintro (plain | ⟨hp, su, vt⟩ | ⟨hq, sv, ut⟩)
    · exact keep plain
    · exact trans (.step (keep su) (Or.inr (Or.inl ⟨rfl, rfl, hp⟩))) (keep vt)
    · exact trans (.step (keep sv) (Or.inr (Or.inr ⟨rfl, rfl, hq⟩))) (keep ut)

theorem opposite_cannot_both_matter {G : V → V → Prop} {s t u v : V} (blocked : ¬ Reach G s t)
    (forward : Reach G s u ∧ Reach G v t) (backward : Reach G s v ∧ Reach G u t) : False :=
  blocked (trans forward.1 backward.2)

/-- If a common path and cut force opposite values of the same raw bit, that bit
    already is the entire residual decision. -/
theorem singleton_decision {X : Type} (hall bit : X → Prop) [DecidablePred hall]
    (path : ∀ x, ¬ hall x → ¬ bit x) (cut : ∀ x, hall x → bit x) :
    ∀ x, hall x ↔ bit x := by
  intro x
  exact ⟨cut x, fun b => by
    by_cases h : hall x
    · exact h
    · exact False.elim (path x h b)⟩

#print axioms pair_reach
#print axioms opposite_cannot_both_matter
#print axioms singleton_decision
end OppositeArcs
