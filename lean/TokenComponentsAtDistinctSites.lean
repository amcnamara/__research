import Std

namespace TokenComponentsAtDistinctSites

variable {V I T : Type}

/-- Only vertices in nontrivial components are used. The semantic
tag and the genuine occurrence at each column are proof tools. -/
structure Columns (V I T : Type) where
  site : V → I
  tag : V → T
  base : T → I → V
  baseTag : ∀ t i, tag (base t i) = t
  baseSite : ∀ t i, site (base t i) = i
  other : ∀ i : I, ∃ j, i ≠ j
  conflict : V → V → Prop
  cross : ∀ a b, conflict a b ↔ site a ≠ site b ∧ tag a = tag b

inductive Connected (edge : V → V → Prop) (a : V) : V → Prop
  | same : Connected edge a a
  | step {b c} : Connected edge a b → edge b c → Connected edge a c

theorem sameToken (g : Columns V I T) (a b : V) :
    Connected g.conflict a b ↔ g.tag a = g.tag b := by
  constructor
  · intro path
    induction path with
    | same => rfl
    | step _ edge ih => exact ih.trans ((g.cross _ _).mp edge).2
  · intro tag
    by_cases hs : g.site a = g.site b
    · obtain ⟨j,hj⟩ := g.other (g.site a)
      let v := g.base (g.tag a) j
      have hv : g.site v = j := g.baseSite _ _
      have ht : g.tag v = g.tag a := g.baseTag _ _
      have f : g.conflict a v := (g.cross a v).mpr
        ⟨fun h => hj (h.trans hv), ht.symm⟩
      have l : g.conflict v b := (g.cross v b).mpr
        ⟨fun h => hj ((hs.trans h.symm).trans hv), ht.trans tag⟩
      exact .step (.step .same f) l
    · exact .step .same ((g.cross a b).mpr ⟨hs, tag⟩)

theorem everySite (g : Columns V I T) (a : V) (i : I) :
    ∃ v, Connected g.conflict a v ∧ g.site v = i := by
  refine ⟨g.base (g.tag a) i, (sameToken g _ _).mpr ?_, g.baseSite _ _⟩
  exact (g.baseTag _ _).symm

/-- Any label implied by every copy in a column agrees with the
genuine leaf, even if some other copies imply it only one way. -/
theorem commonTarget (g : Columns V I T) (r : V → V → Prop)
    (toLeaf : ∀ v, r v (g.base (g.tag v) (g.site v)))
    (a : V) (target : ∀ v, Connected g.conflict a v → g.site v = g.site a → r v a) :
    r a (g.base (g.tag a) (g.site a)) ∧ r (g.base (g.tag a) (g.site a)) a :=
  ⟨toLeaf a, target _ ((sameToken g _ _).mpr (g.baseTag _ _).symm) (g.baseSite _ _)⟩

/-- Each selected occurrence forces its raw site bit. Starting with
either sign of token, normalize the same first site to true. -/
theorem recoverSigns (g : Columns V I T) (sign : T → Bool)
    (coord : I → Bool) (raw : V → Bool) (root : V) (sites : I → V) (i₀ : I)
    (observed : ∀ v, raw v = (coord (g.site v) == sign (g.tag v)))
    (connected : ∀ i, Connected g.conflict root (sites i))
    (ordered : ∀ i, g.site (sites i) = i) (i : I) :
    (raw (sites i) == raw (sites i₀)) = (coord i == coord i₀) := by
  rw [observed, observed, ordered, ordered,
      ← (sameToken g _ _).mp (connected i), ← (sameToken g _ _).mp (connected i₀)]
  cases sign (g.tag root) <;> cases coord i <;> cases coord i₀ <;> decide

#print axioms recoverSigns
#print axioms sameToken
#print axioms everySite
#print axioms commonTarget
end TokenComponentsAtDistinctSites
