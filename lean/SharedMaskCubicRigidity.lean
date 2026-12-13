import Std.Tactic

/-! A shared swap puts every discrepancy at a given field point in one
binary line. Root counts and a bound on the frequency of a fixed nonzero
line generator then force every coefficient column to vanish. -/

namespace SharedMaskCubicRigidity
open Classical

variable {α ι μ : Type}

private theorem yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all

noncomputable def hits (p : α → Prop) (xs : List α) : Nat :=
  (xs.filter (fun a => decide (p a))).length

private theorem cover (xs : List α) (p q r : α → Prop)
    (h : ∀ a ∈ xs, p a ∨ q a ∨ r a) :
    xs.length ≤ hits p xs + hits q xs + hits r xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    specialize ih fun b hb => h b (.tail _ hb)
    specialize h a (.head _)
    simp only [hits, List.filter_cons, decide_eq_true_eq] at *
    split <;> split <;> split <;> simp only [List.length_cons] at * <;> rcases h with h | h | h <;> first | contradiction | omega

/-- Columns are indexed by affine coefficients. Each column is a function
of a point and a binary mask. A zero column means zero on the full domain.
The root and frequency hypotheses are separate finite-field obligations. -/
theorem rigidity (xs : List α) (cols : ι → α → μ → Bool) (delta : α → ι → Bool)
    (r k : Nat)
    (shared : ∀ a ∈ xs, ∀ m, (∀ i, cols i a m = false) ∨ (∀ i, cols i a m = delta a i))
    (roots : ∀ i, cols i ≠ (fun _ _ => false) →
      hits (fun a => ∀ m, cols i a m = false) xs ≤ r)
    (agree : ∀ i j, cols i ≠ cols j → hits (fun a => cols i a = cols j a) xs ≤ r)
    (few : ∀ v : ι → Bool, (∃ i, v i = true) → hits (fun a => delta a = v) xs ≤ k)
    (many : 3*r < xs.length) (wide : r+k < xs.length) :
    ∀ i, cols i = (fun _ _ => false) := by
  intro i
  apply Classical.byContradiction
  intro hi
  have hr := roots i hi
  have unique : ∀ j, cols j = (fun _ _ => false) ∨ cols j = cols i := by
    intro j
    by_cases hz : cols j = (fun _ _ => false)
    · exact Or.inl hz
    right
    apply Classical.byContradiction
    intro hn
    have bound := cover xs (fun a => ∀ m, cols i a m = false)
      (fun a => ∀ m, cols j a m = false) (fun a => cols j a = cols i a) (by
        intro a ha
        by_cases h : delta a i = false
        · exact Or.inl fun m => (shared a ha m).elim (· i) (fun e => (e i).trans h)
        by_cases g : delta a j = false
        · exact Or.inr (Or.inl fun m => (shared a ha m).elim (· j) (fun e => (e j).trans g))
        right
        right
        funext m
        rcases shared a ha m with e | e
        · rw [e i, e j]
        · rw [e i, e j, yes h, yes g])
    have h1 := roots j hz
    have h2 := agree j i hn
    omega
  let v : ι → Bool := fun j => decide (cols j = cols i)
  have h3 := few v ⟨i, by simp [v]⟩
  have bound := cover xs (fun a => ∀ m, cols i a m = false)
    (fun a => delta a = v) (fun _ => False) (by
      intro a ha
      by_cases h : ∀ m, cols i a m = false
      · exact Or.inl h
      obtain ⟨m, hm⟩ := not_forall.mp h
      rcases shared a ha m with e | e
      · exact False.elim (hm (e i))
      right
      left
      funext j
      rw [← e j]
      rcases unique j with h0 | h1
      · have ne : cols j ≠ cols i := fun he => hi (he.symm.trans h0)
        simp [v, ne, h0, show (fun (_ : α) (_ : μ) => false) ≠ cols i from Ne.symm hi]
      · simp [v, h1, yes hm])
  have empty : hits (fun _ => False) xs = 0 := by simp [hits]
  omega

#print axioms rigidity
end SharedMaskCubicRigidity
