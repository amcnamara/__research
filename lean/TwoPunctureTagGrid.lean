import Std.Tactic

/- The graph input to these lemmas is a pair of tagged favourites at a
   double puncture. The price-six geometry and the caps themselves are
   separate hypotheses, verified in the accompanying finite argument. -/
namespace TwoPunctureTagGrid

variable {A B I J T : Type}

/-- At a corner of level thirteen both axes give a single choice on
    their price-six descendants, in one of two disjoint registers. -/
def Corner (a : A) (b : B) (w : Sum A B) : Prop :=
  w = Sum.inl a ∨ w = Sum.inr b

theorem incompatible {a c : A} {b d : B} {w : Sum A B}
    (h : Corner a b w) (g : Corner c d w) (ac : a ≠ c) (bd : b ≠ d) :
    False := by
  rcases h with h | h <;> rcases g with g | g <;> simp_all

/-- If both rows change on the same triple, some two changes are
    on different pairs. Their doubles meet in a three-hole anchor. -/
theorem two_rows {W : Type} (f g : J → W)
    (third : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j)
    (separate : ∀ i j k, f i ≠ f j → k ≠ i → k ≠ j → g i = g k ∧ g j = g k) :
    (∀ i j, f i = f j) ∨ (∀ i j, g i = g j) := by
  classical
  by_cases h : ∀ i j, f i = f j
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  obtain ⟨j, hj⟩ := Classical.not_forall.mp hi
  obtain ⟨k, ki, kj⟩ := third i j
  obtain ⟨ik, jk⟩ := separate i j k hj ki kj
  have same : ∀ l, g i = g l := by
    intro l
    by_cases li : l = i
    · rw [li]
    by_cases lj : l = j
    · exact lj.symm ▸ (ik.trans jk.symm)
    exact (separate i j l hj li lj).1
  exact fun x y => (same x).symm.trans (same y)

/-- The two-row alternative corresponds to strongly linked roots.
    The three-row alternative only needs the price-six intersections. -/
theorem capped_rows_impossible
    (row : I → J → Sum A B) (own : I → A)
    (distinct : ∀ i k, i ≠ k → own i ≠ own k)
    (third : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j)
    (shape : (∃ i k, i ≠ k ∧ row i = row k) ∨
      (∃ i k l : I, i ≠ k ∧ k ≠ l ∧ i ≠ l))
    (separate : ∀ i k, i ≠ k → ∀ e f t, row i e ≠ row i f →
      t ≠ e → t ≠ f → row k e = row k t ∧ row k f = row k t)
    (agree : ∀ i k, i ≠ k → ∃ j, row i j = row k j)
    (legal : ∀ i a, (∀ j, row i j = Sum.inl a) → a = own i)
    (other : ∀ i k, i ≠ k → ∀ b,
      (∀ j, row i j = Sum.inr b) → (∀ j, row k j = Sum.inr b) →
      ∃ u v : B, u ≠ v ∧ ∃ w, Corner (own i) u w ∧
        Corner (own k) u w ∧ Corner (own i) v w) :
    False := by
  have pair := fun i k h => two_rows (row i) (row k) third (separate i k h)
  have conflict (i k : I) (ne : i ≠ k)
      (ci : ∀ e f, row i e = row i f) (ck : ∀ e f, row k e = row k f) : False := by
    obtain ⟨e, eq⟩ := agree i k ne
    cases h : row k e with
    | inl a =>
      have hi := legal i a (fun j => (ci j e).trans (eq.trans h))
      have hk := legal k a (fun j => (ck j e).trans h)
      exact distinct i k ne (hi.symm.trans hk)
    | inr b =>
      obtain ⟨u, v, uv, w, _, a, c⟩ := other i k ne b
        (fun j => (ci j e).trans (eq.trans h)) (fun j => (ck j e).trans h)
      exact incompatible a c (distinct i k ne).symm uv
  rcases shape with ⟨i, k, ne, eq⟩ | ⟨i, k, l, ik, kl, il⟩
  · rcases pair i k ne with h | h
    · exact conflict i k ne h (eq ▸ h)
    · exact conflict i k ne (eq.symm ▸ h) h
  · rcases pair i k ik with hi | hk
    · rcases pair k l kl with hk | hl
      · exact conflict i k ik hi hk
      · exact conflict i l il hi hl
    · rcases pair i l il with hi | hl
      · exact conflict i k ik hi hk
      · exact conflict k l kl hk hl

/-- For a chain with successive pieces in the two priorities and the
    residual domain, a tag change at a boundary costs at most one run. -/
def prefixed (p q : Prop) [Decidable p] [Decidable q] (a b r : T) :=
  if p then a else if q then b else r

theorem prepend (x y : T) (p q p' q' : Prop)
    [Decidable p] [Decidable q] [Decidable p'] [Decidable q']
    (grow : p → p') (rise : q → q')
    (i j : Nat) (bound : j ≤ 15) (lower : i ≤ j)
    (change : x ≠ y → i < j) (a b : T)
    (diff : prefixed p q a b x ≠ prefixed p' q' a b y) :
    (if p then 17 else if q then 16 else i) <
    (if p' then 17 else if q' then 16 else j) := by
  unfold prefixed at diff
  by_cases hp : p <;> by_cases hq : q <;> by_cases hp' : p' <;> by_cases hq' : q' <;>
    simp_all <;> omega

#print axioms incompatible
#print axioms two_rows
#print axioms capped_rows_impossible
#print axioms prepend
end TwoPunctureTagGrid
