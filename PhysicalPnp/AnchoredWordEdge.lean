import PhysicalPnp.AnchoredWordRecords

/-! A graph rule forbids selecting both ends of an edge. An assignment
selecting both endpoints of one edge and an arbitrary independent subset
of its non-neighbors can be repaired at either endpoint. -/
namespace PhysicalPnp.AnchoredWord.Records

def Independent (adj : Fin n → Fin n → Prop) (a : Fin n → Bool) : Prop :=
  ∀ i j, adj i j → ¬ (a i = true ∧ a j = true)

def edgeWords (l r : Fin n) (free : Finset (Fin n)) (a : free → Bool) (i : Fin n) : Bool :=
  if i = l ∨ i = r then true else if h : i ∈ free then a ⟨i, h⟩ else false

private theorem supported (l r : Fin n) (free : Finset (Fin n)) (a : free → Bool) (i : Fin n)
    (on : edgeWords l r free a i = true) : i = l ∨ i = r ∨ i ∈ free := by
  by_contra! outsider
  simp [edgeWords, outsider.1, outsider.2.1, outsider.2.2] at on

private theorem safe (adj : Fin n → Fin n → Prop) (symm : ∀ i j, adj i j → adj j i)
    (irrefl : ∀ i, ¬ adj i i) (kept : Fin n) (free : Finset (Fin n))
    (apart : ∀ i ∈ free, ¬ adj kept i) (ind : ∀ i ∈ free, ∀ j ∈ free, ¬ adj i j)
    (a : Fin n → Bool) (support : ∀ i, a i = true → i = kept ∨ i ∈ free) : Independent adj a := by
  intro i j edge both
  rcases support i both.1 with rfl | hi <;> rcases support j both.2 with rfl | hj
  · exact irrefl _ edge
  · exact apart _ hj edge
  · exact apart _ hi (symm _ _ edge)
  · exact ind _ hi _ hj edge

theorem edge_bound (adj : Fin n → Fin n → Prop) (symm : ∀ i j, adj i j → adj j i)
    (irrefl : ∀ i, ¬ adj i i) (l r : Fin n) (edge : adj l r) (free : Finset (Fin n))
    (inside : ∀ i ∈ free, l < i ∧ i < r) (left : ∀ i ∈ free, ¬ adj l i)
    (right : ∀ i ∈ free, ¬ adj r i) (ind : ∀ i ∈ free, ∀ j ∈ free, ¬ adj i j)
    (rules : List Ban) (exact_ : ∀ a, Valid rules (List.ofFn a) ↔ Independent adj a) :
    2 ^ free.card ≤ rules.length := by
  apply necessary rules l r false free inside (edgeWords l r free)
  · intro a i
    have range := inside _ i.property
    simp [edgeWords, range.1.ne', range.2.ne, i.property]
  · intro a good
    exact (exact_ _).mp good l r edge ⟨by simp [edgeWords], by simp [edgeWords]⟩
  · intro a
    apply (exact_ _).mpr
    apply safe adj symm irrefl r free right ind
    intro i on
    by_cases e : i = l
    · subst i
      rw [Function.update_self] at on
      contradiction
    · rw [Function.update_of_ne e] at on
      exact (supported l r free a i on).resolve_left e
  · intro a
    apply (exact_ _).mpr
    apply safe adj symm irrefl l free left ind
    intro i on
    by_cases e : i = r
    · subst i
      rw [Function.update_self] at on
      contradiction
    · rw [Function.update_of_ne e] at on
      rcases supported l r free a i on with first | second | member
      · exact Or.inl first
      · contradiction
      · exact Or.inr member

end PhysicalPnp.AnchoredWord.Records
