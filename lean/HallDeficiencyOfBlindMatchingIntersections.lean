import Std.Tactic

namespace BlindHallIntersection

noncomputable def card {V : Type} : List V → (V → Prop) → Nat
  | [], _ => 0
  | x :: xs, p => by classical exact (if p x then 1 else 0) + card xs p

private theorem card_mono (xs : List V) (p q : V → Prop) (h : ∀ a, p a → q a) :
    card xs p ≤ card xs q := by
  induction xs with
  | nil => simp [card]
  | cons x xs ih =>
    by_cases hp : p x
    · simp [card, hp, h x hp, ih]
    · by_cases hq : q x <;> simp [card, hp, hq] <;> omega

private theorem inclusion (xs : List V) (p q : V → Prop) :
    card xs (fun x => p x ∧ q x) + card xs (fun x => p x ∨ q x) =
      card xs p + card xs q := by
  induction xs with
  | nil => simp [card]
  | cons x xs ih =>
    by_cases hp : p x <;> by_cases hq : q x <;>
      simp only [card, hp, hq, and_self, or_self, and_true, true_and, false_and,
        and_false, or_true, true_or, false_or, or_false, if_neg, if_true, not_false_eq_true] <;> omega

def neighbor (e : R → C → Prop) (p : R → Prop) (j : C) := ∃ i, p i ∧ e i j

noncomputable def deficiency (rows : List R) (cols : List C) (e : R → C → Prop)
    (p : R → Prop) : Int := (card rows p : Int) - (card cols (neighbor e p) : Int)

/-- The image of an intersection lies in both neighborhoods. The image of the
union lies in their union. Count actual named rows and columns separately. -/
theorem supermodular (rows : List R) (cols : List C) (e : R → C → Prop) (p q : R → Prop) :
    deficiency rows cols e p + deficiency rows cols e q ≤
      deficiency rows cols e (fun i => p i ∧ q i) + deficiency rows cols e (fun i => p i ∨ q i) := by
  have hm := card_mono cols (neighbor e (fun i => p i ∧ q i))
      (fun j => neighbor e p j ∧ neighbor e q j) (by
        rintro j ⟨i, ⟨hp,hq⟩, he⟩
        exact ⟨⟨i,hp,he⟩,⟨i,hq,he⟩⟩)
  have hu := card_mono cols (neighbor e (fun i => p i ∨ q i))
      (fun j => neighbor e p j ∨ neighbor e q j) (by
        rintro j ⟨i, hp | hq, he⟩
        · exact Or.inl ⟨i,hp,he⟩
        · exact Or.inr ⟨i,hq,he⟩)
  have hc := inclusion cols (neighbor e p) (neighbor e q)
  have hr := inclusion rows p q
  simp only [deficiency]
  omega

/-- Rank n−1 supplies this upper bound of one on every row-set deficiency. -/
theorem common_rows (rows : List R) (cols : List C) (e : R → C → Prop)
    (bound : ∀ p, deficiency rows cols e p ≤ 1) (p q : R → Prop)
    (hp : deficiency rows cols e p = 1) (hq : deficiency rows cols e q = 1) :
    deficiency rows cols e (fun i => p i ∧ q i) = 1 := by
  have hs := supermodular rows cols e p q
  have hu := bound (fun i => p i ∨ q i)
  have hi := bound (fun i => p i ∧ q i)
  omega

/-- A retained triple of the four old terminals omits an endpoint of one
of the two candidate diagonal edges. Inserting that edge preserves the word. -/
theorem some_diagonal_avoids (r₀ r₁ c₀ c₁ : Bool)
    (one_omitted : !(r₀ && r₁ && c₀ && c₁) = true) :
    (r₀ && c₀) = false ∨ (r₁ && c₁) = false := by
  cases r₀ <;> cases r₁ <;> cases c₀ <;> cases c₁ <;> simp_all

#print axioms some_diagonal_avoids
#print axioms supermodular
#print axioms common_rows
end BlindHallIntersection
