import ComparingTwoEarlierSites

/-! If three corrected parities are jointly onto, no nonempty affine
event can leave them on the four thresholds of a fixed path. -/

namespace SafeFind.Feedback.Parity
abbrev V := Bool × Bool × Bool

def inc (v : V) : Prop :=
  (v.1=true → v.2.1=true) ∧ (v.2.1=true → v.2.2=true)

instance (v : V) : Decidable (inc v) := by unfold inc; infer_instance

def change (v w : V) : V := (v.1 ^^ w.1,v.2.1 ^^ w.2.1,v.2.2 ^^ w.2.2)

private theorem disjoint : ∀ r : V, (∀ v : V, inc v ∨ inc (change r v)) →
    ∀ v : V, inc v → ¬inc (change r v) := by
  simp only [Prod.forall]
  decide

theorem breakThreshold {D : Type} (f : D → V) (test : D → Bool)
    (reachable : ∀ v, ∃ x, f x=v)
    (affine : ∀ x y z, ∃ d,
      f d=change (change (f x) (f y)) (f z) ∧ test d=((test x ^^ test y) ^^ test z))
    (active : ∃ x, test x=true) :
    ∃ x, test x=true ∧ ¬inc (f x) := by
  by_cases fault : ∃ x, test x=true ∧ ¬inc (f x)
  · exact fault
  exfalso
  have stays (x) (t : test x=true) : inc (f x) := by
    by_cases h : inc (f x)
    · exact h
    · exact False.elim (fault ⟨_,t,h⟩)
  obtain ⟨x,tx⟩ := active
  obtain ⟨y,fy⟩ := reachable (false,true,false)
  have ty : test y=false := by
    cases e : test y
    · rfl
    · have bad := stays y e
      rw [fy] at bad
      exact False.elim ((by decide : ¬inc (false,true,false)) bad)
  let r := change (f x) (f y)
  have partner (z) (tz : test z=false) : inc (change r (f z)) := by
    obtain ⟨d,eq,td⟩ := affine x y z
    rw [tx,ty,tz] at td
    rw [show change r (f z)=f d from eq.symm]
    exact stays d td
  have cover (v : V) : inc v ∨ inc (change r v) := by
    obtain ⟨z,rfl⟩ := reachable v
    cases tz : test z
    · exact Or.inr (partner z tz)
    · exact Or.inl (stays z tz)
  have must (z) (hz : inc (f z)) : test z=true := by
    cases t : test z
    · exact False.elim (disjoint r cover _ hz (partner z t))
    · rfl
  obtain ⟨a,ha⟩ := reachable (false,false,false)
  obtain ⟨b,hb⟩ := reachable (false,false,true)
  obtain ⟨c,hc⟩ := reachable (false,true,true)
  obtain ⟨d,eq,td⟩ := affine a b c
  rw [must a (by rw [ha]; decide),must b (by rw [hb]; decide),
    must c (by rw [hc]; decide)] at td
  have hd := stays d td
  rw [eq,ha,hb,hc] at hd
  exact (by decide : ¬inc (false,true,false)) hd

#print axioms breakThreshold
end SafeFind.Feedback.Parity
