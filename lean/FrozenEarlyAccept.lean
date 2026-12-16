/-!
Guarded substitution on local Boolean proof lines. The source and
target valuations below range over ALL assignments, not just actual
executions. In particular the output-one guard need not hold at the
real evaluation. Uniformity and size of the gate substitutions are
separate conditions on the machine construction.
-/

namespace FrozenEarlyAccept

variable {X Y I J : Type} {n : Nat}

/-- Repeated parents allow single or double implications. For a tautology
any source equation will do. Leaves may use a consequence of one axiom,
which can be expanded into two ordinary indexed lines. -/
def Local (eqn : I → X → Prop) (line : Fin n → X → Prop) : Prop :=
  ∀ t, (∃ i, ∀ x, eqn i x → line t x) ∨
    (∃ a b c, a < t ∧ b < t ∧ c < t ∧
      ∀ x, line a x → line b x → line c x → line t x)

theorem sound {eqn : I → X → Prop} {line : Fin n → X → Prop}
    (valid : Local eqn line) (x : X) (actual : ∀ i, eqn i x) (t : Fin n) :
    line t x := by
  refine (measure (fun t : Fin n => t.val)).wf.induction (C := fun j => line j x) t ?_
  intro t ih
  rcases valid t with ⟨i, leaf⟩ | ⟨a,b,c,ha,hb,hc,join⟩
  · exact leaf x (actual i)
  · exact join x (ih a ha) (ih b hb) (ih c hc)

def guarded (one : X → Prop) (subst : X → Y) (line : Fin n → Y → Prop) :
    Fin n → X → Prop := fun t x => one x → line t (subst x)

theorem pullback {source : I → X → Prop} {target : J → Y → Prop}
    {line : Fin n → Y → Prop} {one : X → Prop} {subst : X → Y}
    (valid : Local target line)
    (leafMap : ∀ j, ∃ i, ∀ x, source i x → one x → target j (subst x)) :
    Local source (guarded one subst line) := by
  intro t
  rcases valid t with ⟨j, leaf⟩ | ⟨a,b,c,ha,hb,hc,join⟩
  · obtain ⟨i, h⟩ := leafMap j
    exact Or.inl ⟨i, fun x base guard => leaf _ (h x base guard)⟩
  · exact Or.inr ⟨a,b,c,ha,hb,hc,fun x p q r guard =>
      join (subst x) (p guard) (q guard) (r guard)⟩

theorem denies {line : Fin n → Y → Prop} {one : X → Prop} {subst : X → Y}
    {accept : Y → Prop} (last : Fin n)
    (reject : ∀ y, line last y → ¬ accept y)
    (early : ∀ x, one x → accept (subst x)) :
    ∀ x, guarded one subst line last x → ¬ one x :=
  fun x proof guard => reject _ (proof guard) (early x guard)

#print axioms sound
#print axioms pullback
#print axioms denies
end FrozenEarlyAccept
