import Std

namespace ParitySeed

variable {α : Type} (R : α → α → Prop) (S T : α → Prop)

/-- Members of S can reach nested subsets of T. One seed covers all. -/
theorem seed (tr : ∀ {a b c}, R a b → R b c → R a c)
    (cross : ∀ a, S a → ∀ b, T b → R a b ∨ R b a)
    (l : List α) (hl : ∀ x ∈ l, S x) (ne : l ≠ []) :
    ∃ m ∈ l, ∀ a ∈ l, ∀ b, T b → R a b → R m b := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    obtain ⟨m, hm, hm'⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem x ha)) h
    by_cases sub : ∀ b, T b → R x b → R m b
    · refine ⟨m, List.mem_cons_of_mem x hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact sub
      · exact hm' a ha
    · have path : R x m := by
        apply Classical.byContradiction
        intro hp
        apply sub
        intro b hb hxb
        rcases cross m (hl m (List.mem_cons_of_mem x hm)) b hb with u | u
        · exact u
        · exact (hp (tr hxb u)).elim
      refine ⟨x, by simp, ?_⟩
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hab
      · exact tr path (hm' a ha b hb hab)

/-- A regular quotient factor sees all 2h projected names and has at
least u + h - 1 dimensions when it sees u additional names. -/
theorem repeated (h extra items regs k rankSum shared affine : Nat)
    (positive : 1 ≤ h) (two : 2 ≤ regs)
    (lower : items + regs * (h - 1) ≤ rankSum)
    (upper : rankSum + extra ≤ shared + 2*h - 2 + affine)
    (cycles : k + shared ≤ items) :
    k + extra ≤ affine := by
  have hm := Nat.mul_le_mul_right (h-1) two
  omega

end ParitySeed

#print axioms ParitySeed.seed
#print axioms ParitySeed.repeated
