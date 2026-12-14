namespace SplittingPairedNormalSpaces
abbrev Side (α : Type) := α → Bool
variable {α : Type}

def inter (S T : Side α) : Side α := fun i => S i && T i
def union (S T : Side α) : Side α := fun i => S i || T i
def rev (S : Side α) : Side α := fun i => !(S i)

/-- In the paired-column construction, the hypothesis 'bound' comes from
restricting the chosen triangular relations to columns outside the bag. -/
theorem split (f w : Side α → Nat) (B Z : Side α)
    (symm : ∀ S, f (rev S) = f S)
    (sub : ∀ S T, f (inter S T) + f (union S T) ≤ f S + f T)
    (bound : ∀ S, w S ≤ f (inter S (rev B)))
    (a : f Z < w Z) (b : f Z < w (rev Z)) :
    (∃ i, inter B Z i = true) ∧ (∃ j, inter B (rev Z) j = true) ∧
      f (inter B Z) < f B ∧ f (inter B (rev Z)) < f B := by
  have drop (S : Side α) (lt : f S < w (rev S)) : f (inter B S) < f B := by
    have eq : inter (rev S) (rev B) = rev (union B S) := by
      funext i
      unfold inter rev union
      cases B i <;> cases S i <;> rfl
    have t := bound (rev S)
    rw [eq, symm] at t
    have r := sub B S
    omega
  have nonempty (S : Side α) (lt : f (inter B (rev S)) < f B) :
      ∃ i, inter B S i = true := by
    apply Classical.byContradiction
    intro bad
    have eq : inter B (rev S) = B := by
      funext i
      have no : inter B S i ≠ true := fun h => bad ⟨i,h⟩
      unfold inter at no
      unfold inter rev
      cases h : B i <;> cases k : S i <;> first | rfl | exact False.elim (no (by rw [h,k]; rfl))
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have rr : rev (rev Z) = Z := by
    funext i
    unfold rev
    cases Z i <;> rfl
  have r := drop (rev Z) (by rw [rr, symm]; exact a)
  have l := drop Z b
  exact ⟨nonempty Z r, nonempty (rev Z) (by rw [rr]; exact l), l, r⟩

#print axioms split
end SplittingPairedNormalSpaces
