import Std.Tactic

namespace HallOrdinaryAntipode

variable {V I R : Type}

/-- A loss costs one step from any common-price parent. -/
theorem guardedFlat (p q k : Nat) (u w : R)
    (diff : Prop) (cap : diff → p ≤ k) (anchor : p ≤ k → u = w)
    (lost : u = w → q < p) (retained : k ≤ q) : ¬diff := by
  intro h
  have hp := cap h
  exact (Nat.not_lt_of_ge (Nat.le_trans hp retained)) (lost (anchor hp))

/-- All the near-constant live slices have one common main value. -/
theorem commonValue (C : I → R) (A : V → R) (i₀ : I)
    (overlap : ∀ i j, ∃ v, A v = C i ∧ A v = C j) :
    ∃ w, ∀ i, C i = w := by
  refine ⟨C i₀, fun i => ?_⟩
  obtain ⟨_,hi,hj⟩ := overlap i i₀
  exact hi.symm.trans hj

/-- Off the antipode, exceptions must avoid all the same signs.
A coordinate need only be retained once, independently of the live hit. -/
theorem loneException (coord : V → I → Bool)
    (ext : ∀ u v, (∀ i, coord u i = coord v i) → u = v)
    (live retained : I → Bool) (A : V → R) (c : R)
    (flat : ∀ u i j, coord u i = live i → coord u j = retained j → A u = c)
    (u v : V) (hu : A u ≠ c) (hv : A v ≠ c)
    (lu : ∃ i, coord u i = live i) (lv : ∃ i, coord v i = live i) :
    u = v := by
  obtain ⟨i,hi⟩ := lu
  obtain ⟨k,hk⟩ := lv
  apply ext
  intro j
  have a : coord u j ≠ retained j := fun h => hu (flat u i j hi h)
  have b : coord v j ≠ retained j := fun h => hv (flat v k j hk h)
  revert a b
  cases coord u j <;> cases coord v j <;> cases retained j <;> decide

/-- A two-point switched witness would exhaust both exceptions. -/
theorem exhaust (z x y : V) (A : V → R) (c sw : R)
    (one : ∀ u v, A u ≠ c → A v ≠ c → u ≠ z → v ≠ z → u = v)
    (different : c ≠ sw) (hx : A x = sw) (hy : A y = sw) (xy : x ≠ y) :
    (x = z ∨ y = z) ∧ (∀ v, A v ≠ c → v = x ∨ v = y) := by
  have dx := fun (h : A x = c) => different (h.symm.trans hx)
  have dy := fun (h : A y = c) => different (h.symm.trans hy)
  by_cases h : x = z
  · have b : y ≠ z := fun g => xy (h.trans g.symm)
    refine ⟨Or.inl h, fun v hv => ?_⟩
    by_cases t : v = z
    · exact Or.inl (t.trans h.symm)
    exact Or.inr (one v y hv dy t b)
  · have b : y = z := by
      exact Classical.byContradiction fun t => xy (one x y dx dy h t)
    refine ⟨Or.inr b, fun v hv => ?_⟩
    by_cases t : v = z
    · exact Or.inr (t.trans b.symm)
    exact Or.inl (one v x hv dx t h)

#print axioms guardedFlat
#print axioms commonValue
#print axioms loneException
#print axioms exhaust
end HallOrdinaryAntipode
