namespace CrossedMenuDifferences

variable {V : Type} (add : V → V → V) (C : V → Prop)

/-- A row separates two entries of the menu. C contains all the
differences separated by the row and is closed under addition. -/
theorem whole (tel : ∀ a b c, add (add a b) (add b c) = add a c)
    (closed : ∀ u v, C u → C v → C (add u v))
    (X : V → Prop) (r : V → Bool)
    (hit : ∃ u v, X u ∧ X v ∧ r u ≠ r v)
    (contains : ∀ a b, X a → X b → r a ≠ r b → C (add a b))
    {x y} (hx : X x) (hy : X y) : C (add x y) := by
  by_cases eq : r x = r y
  · obtain ⟨u,v,hu,hv,ne⟩ := hit
    have bridge : ∃ z, X z ∧ r x ≠ r z := by
      by_cases p : r x = r u
      · exact ⟨v,hv,p.symm ▸ ne⟩
      · exact ⟨u,hu,p⟩
    obtain ⟨z,hz,nz⟩ := bridge
    have zy : r z ≠ r y := fun e => nz (eq.trans e.symm)
    rw [← tel x z y]
    exact closed _ _ (contains x z hx hz nz) (contains z y hz hy zy)
  · exact contains x y hx hy eq

/-- The two totals may use arbitrarily many menus. Each pair in the list
gives the two entries selected at that slot. -/
theorem totals (z : V)
    (shuffle : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d))
    (zero : C (add z z)) (closed : ∀ u v, C u → C v → C (add u v))
    (L : List (V × V)) (valid : ∀ p ∈ L, C (add p.1 p.2)) :
    C (add ((L.map Prod.fst).foldr add z) ((L.map Prod.snd).foldr add z)) := by
  induction L with
  | nil => exact zero
  | cons p L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [shuffle]
    exact closed _ _ (valid p (List.mem_cons_self)) (ih (fun q h => valid q (List.mem_cons_of_mem _ h)))

/-- On projecting by the difference of two entries, each compatible
lift of the other slots can be repaired by choosing a member of the pair. -/
theorem pair (flip : ∀ a b c, add (add a b) (add c b) = add a c)
    {a b rest goal : V}
    (modulo : rest = add goal a ∨ rest = add (add goal a) (add b a))
    (undo : ∀ x y, add (add x y) y = x) :
    add rest a = goal ∨ add rest b = goal := by
  rcases modulo with h|h
  · exact Or.inl (by rw [h,undo])
  · exact Or.inr (by rw [h,flip,undo])

#print axioms whole
#print axioms totals
#print axioms pair

end CrossedMenuDifferences
