/- In fixed-width history slots, each turn selecting an answer from a
single old bit leaves every individual field a function of one input.
The varying unary terminator in OneHistoryRead breaks that premise. -/
namespace ReadingFixedPositions

variable {I : Type} {A : Type} {B : Type}
abbrev Inputs (I : Type) := I → Bool

def Local (f : Inputs I → A) :=
  ∃ (i : I) (g : Bool → A), ∀ x, f x = g (x i)

theorem project {f : Inputs I → A} (hf : Local f) (g : A → B) :
    Local (fun x => g (f x)) := by
  obtain ⟨i,h,e⟩ := hf
  exact ⟨i, fun b => g (h b),fun x => congrArg g (e x)⟩

/-- The address may refer to a fixed field of any previous output. -/
theorem every (f : Nat → Inputs I → A)
    (reads : ∀ k, Local (f k) ∨ ∃ j, j < k ∧
      ∃ g : A → Bool, ∃ h : Bool → A, ∀ x, f k x = h (g (f j x))) :
    ∀ k, Local (f k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases reads k with hp|⟨j,hj,g,h,e⟩
    · exact hp
    · have eq : f k = fun x => h (g (f j x)) := funext e
      rw [eq]
      exact project (project (ih j hj) g) h

/-- At the first crossing assume every crossing answer can lose at a
point of any one-bit fibre. No local rule can safely make that move. -/
theorem lose (f : Inputs I → A) (hf : Local f) (cross : A → Prop)
    (miss : Inputs I → A → Prop)
    (rich : ∀ a, cross a → ∀ i b, ∃ x, x i = b ∧ miss x a)
    (first : ∃ x, cross (f x)) :
    ∃ x, miss x (f x) := by
  obtain ⟨i,g,e⟩ := hf
  obtain ⟨y,hy⟩ := first
  obtain ⟨x,hx,h⟩ := rich _ hy i (y i)
  have eq : f x = f y := by rw [e x,e y,hx]
  exact ⟨x,eq.symm ▸ h⟩

#print axioms every
#print axioms lose

end ReadingFixedPositions
