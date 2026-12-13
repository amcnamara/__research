/- An earlier changed entry defeats a lexicographically minimal public tensor.
   The change is addition over F₂. The caller checks legality and propagation. -/
namespace LexPublicFiber

variable {I : Type} (w : I → Nat) (r : I → I) (T D : I → Bool)

def change (i : I) : Bool := xor (T i) (T (r i) && D i)

/-- When the two arrays first differ, the original cannot have a one there. -/
def minimal : Prop :=
  ∀ i, (∀ j, w j < w i → T j = change r T D j) → T i = true →
    change r T D i = true

theorem zeroOnHeads
    (ret : ∀ i, r (r i) = r i)
    (lower : ∀ i, w (r i) ≤ w i)
    (hits : ∀ i, D i = true → D (r i) = true)
    (lex : minimal w r T D) :
    ∀ i, D i = true → T (r i) = false := by
  suffices ∀ n, ∀ i, w i = n → D i = true → T (r i) = false from
    fun i => this (w i) i rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i wi di
    cases h : T (r i) with
    | false => rfl
    | true =>
      have e : change r T D (r i) = true := by
        apply lex _ _ h
        intro j hj
        have lt : w j < n := wi ▸ Nat.lt_of_lt_of_le hj (lower i)
        cases dj : D j with
        | false => simp [change, dj]
        | true => simp [change, ih (w j) lt j rfl dj]
      simp [change, ret, hits i di, h] at e

theorem noFiber
    (ret : ∀ i, r (r i) = r i)
    (lower : ∀ i, w (r i) ≤ w i)
    (hits : ∀ i, D i = true → D (r i) = true)
    (lex : minimal w r T D)
    (active : I → Prop)
    (propagate : ∀ i, active i → T i = true → D (r i) = true ∧ T (r i) = true) :
    ∀ i, active i → T i = false := by
  intro i hi
  cases h : T i with
  | false => rfl
  | true =>
    obtain ⟨d, yes⟩ := propagate i hi h
    have no := zeroOnHeads w r T D ret lower hits lex (r i) d
    simp [ret, yes] at no

#print axioms LexPublicFiber.zeroOnHeads
#print axioms LexPublicFiber.noFiber

end LexPublicFiber
