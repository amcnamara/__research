import Std

namespace OneOfferPerParityArm

def OddAt {C : Type} (u v : Option C) (c : C) : Prop :=
  (u = some c ∧ v ≠ some c) ∨ (v = some c ∧ u ≠ some c)

-- A fixed selector has a separate arm with both entries none.
-- For free selectors none means a pin or a class containing a selector.
-- live means that the free selector triggers at its low. flip is the
-- change in product value under a simultaneous flip of a passive class.
theorem armCharge {G C S : Type} [DecidableEq C] (hidden live three : G → Prop)
    [DecidablePred live]
    (arm : G → S) (paid : C → Prop)
    (u v : G → Option C) (val : G → Bool) (flip : C → G → Bool)
    (spanValue : (∀ h, hidden h → val h = false) → ∀ g, val g = false)
    (spanFlip : ∀ c, (∀ h, hidden h → flip c h = false) → ∀ g, flip c g = false)
    (fixed : ∀ h, hidden h → ¬live h → val h = false ∧ ∀ c, flip c h = false)
    (paired : ∀ h, hidden h → live h →
      (∀ c, u h = some c ∨ v h = some c → paid c) ∧
      (u h = v h → val h = false))
    (oddFlip : ∀ g c, live g → (flip c g = true ↔ OddAt (u g) (v g) c))
    (corner : ∀ g, live g → three g → val g = false →
      ∃ c, paid c ∧ (u g = some c ∨ v g = some c))
    (common : ∀ g h, arm g = arm h → live g → live h)
    (outer : ∀ g, u g ≠ v g → ∃ h c, arm g = arm h ∧
      OddAt (u h) (v h) c ∧ ¬paid c)
    (inner : ∀ g c, u g = some c → v g = some c →
      (∀ h, arm g = arm h → u h = v h) →
      ∃ h d, arm g = arm h ∧ u h = some d ∧ v h = some d ∧ three h ∧ ¬paid d) :
    (∀ g, val g = false) ∧ (∀ g, three g → ¬live g) := by
  have zero : ∀ c, ¬paid c → ∀ g, flip c g = false := by
    intro c clean
    apply spanFlip c
    intro h hh
    by_cases on : live h
    · cases e : flip c h with
      | false => rfl
      | true =>
        exfalso
        apply clean
        apply (paired h hh on).1 c
        rcases (oddFlip h c on).mp e with h₁ | h₂
        · exact Or.inl h₁.1
        · exact Or.inr h₂.1
    · exact (fixed h hh on).2 c
  have same : ∀ g, live g → u g = v g := by
    intro g on
    by_cases ne : u g = v g
    · exact ne
    exfalso
    obtain ⟨h,c,armEq,oddC,clean⟩ := outer g ne
    have bad := (oddFlip h c (common g h armEq on)).mpr oddC
    rw [zero c clean h] at bad
    contradiction
  have all : ∀ g, val g = false := by
    apply spanValue
    intro h hh
    by_cases on : live h
    · exact (paired h hh on).2 (same h on)
    · exact (fixed h hh on).1
  refine ⟨all,?_⟩
  intro g full on
  obtain ⟨c,_,touch⟩ := corner g on full (all g)
  have ug : u g = some c := touch.elim id (fun t => (same g on).trans t)
  obtain ⟨h,d,armEq,uh,vh,fullH,clean⟩ := inner g c ug
    ((same g on).symm.trans ug) (fun h e => same h (common g h e on))
  obtain ⟨b,paidB,there⟩ := corner h (common g h armEq on) fullH (all h)
  have sameName : d = b := Option.some.inj
    (there.elim (fun t => uh.symm.trans t) (fun t => vh.symm.trans t))
  exact clean (sameName.symm ▸ paidB)

#print axioms armCharge

end OneOfferPerParityArm
