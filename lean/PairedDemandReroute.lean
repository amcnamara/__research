import Std

namespace PairedDemandReroute

variable {A B : Type} [DecidableEq A]

/-- One free site z, possibly forbidden to the incoming token. -/
structure Plan (ok : A → B → Prop) (want : B → Prop) (f : A → B) where
  old : A → B
  newSite : B
  valid : ∀ a, ok a (old a)
  validNew : want newSite
  separate : ∀ a b, old a = old b → a = b
  vacant : ∀ a, old a ≠ newSite
  atMostOne : ∀ a b, old a ≠ f a → old b ≠ f b → a = b

theorem extend (ok : A → B → Prop) (want : B → Prop) (f : A → B)
    (valid : ∀ a, ok a (f a)) (inj : ∀ a b, f a = f b → a = b)
    (z : B) (free : ∀ a, f a ≠ z)
    (sparse : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ok a z ∨ ok b z ∨ ok c z)
    (x y w : B) (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w)
    (wx : want x) (wy : want y) (ww : want w) :
    Nonempty (Plan ok want f) := by
  by_cases h : ∃ u, want u ∧ ∀ a, f a ≠ u
  · obtain ⟨u, hu, avoid⟩ := h
    exact ⟨⟨f, u, valid, hu, inj, avoid, fun _ _ bad _ => (bad rfl).elim⟩⟩
  have occupied (u : B) (hu : want u) : ∃ a, f a = u := by
    apply Classical.byContradiction
    exact fun none => h ⟨u, hu, fun a e => none ⟨a, e⟩⟩
  obtain ⟨a, rfl⟩ := occupied x wx
  obtain ⟨b, rfl⟩ := occupied y wy
  obtain ⟨c, rfl⟩ := occupied w ww
  have canMove : ∃ d, want (f d) ∧ ok d z := by
    rcases sparse a b c (fun e => xy (congrArg f e))
      (fun e => xw (congrArg f e)) (fun e => yw (congrArg f e)) with ha | hb | hc
    · exact ⟨a, wx, ha⟩
    · exact ⟨b, wy, hb⟩
    · exact ⟨c, ww, hc⟩
  obtain ⟨d, hd, allow⟩ := canMove
  refine ⟨⟨fun i => if i = d then z else f i, f d, ?_, hd, ?_, ?_, ?_⟩⟩
  all_goals dsimp only
  · intro i
    split
    · subst i
      exact allow
    · exact valid i
  · intro i j
    split <;> split
    · intros
      exact Eq.trans (by assumption : i = d) (Eq.symm (by assumption))
    · exact fun e => (free j e.symm).elim
    · exact fun e => (free i e).elim
    · exact inj i j
  · intro i
    split
    · exact Ne.symm (free d)
    · exact fun e => (by assumption : i ≠ d) (inj i d e)
  · intro i j hi hj
    split at hi <;> split at hj
    · exact Eq.trans (by assumption : i = d) (Eq.symm (by assumption))
    all_goals first | exact (hi rfl).elim | exact (hj rfl).elim

#print axioms extend
end PairedDemandReroute
