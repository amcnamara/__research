import Init

/- The quotient of affine forms used in the signed Hall compiler is an
   additive group of exponent two. The program derives commuting projection
   actions there. This is the terminal completeness step, without a basis
   or a diagonalization hypothesis. -/
namespace CubicHallCompleteness

variable {I V : Type} [Add V] [Zero V]

def Pure (T : I → V → V) (is : List I) (v : V) : Prop :=
  ∀ i ∈ is, T i v = v ∨ T i v = 0

theorem split (T : I → V → V)
    (shuffle : ∀ p q r s : V, (p + q) + (r + s) = (p + r) + (q + s))
    (double : ∀ v : V, v + v = 0)
    (pack : ∀ u v : V, u + (u + v) = v)
    (linear : ∀ i u v, T i (u + v) = T i u + T i v)
    (z : ∀ i, T i 0 = 0)
    (idem : ∀ i v, T i (T i v) = T i v)
    (comm : ∀ i j v, T j (T i v) = T i (T j v))
    (is : List I) (P : V → Prop)
    (closed : ∀ u v, P u → P v → P (u + v))
    (onPure : ∀ v, Pure T is v → P v) (v : V) : P v := by
  induction is generalizing P v with
  | nil => exact onPure v (by intro i hi; cases hi)
  | cons i rest ih =>
    let Q := fun (w : V) => P (T i w) ∧ P (T i w + w)
    have qclosed : ∀ u w, Q u → Q w → Q (u + w) := by
      intro u w hu hw
      unfold Q at hu hw ⊢
      rw [linear]
      constructor
      · exact closed _ _ hu.1 hw.1
      · rw [shuffle]
        exact closed _ _ hu.2 hw.2
    have leaves : ∀ w, Pure T rest w → Q w := by
      intro w hw
      constructor
      · apply onPure
        intro j hj
        cases hj with
        | head => exact Or.inl (idem i w)
        | tail _ h =>
          rw [comm i j]
          rcases hw j h with a|a
          · exact Or.inl (by rw [a])
          · exact Or.inr (by rw [a,z])
      · apply onPure
        intro j hj
        rw [linear]
        cases hj with
        | head => exact Or.inr (by rw [idem,double])
        | tail _ h =>
          rw [comm i j]
          rcases hw j h with a|a
          · exact Or.inl (by rw [a])
          · exact Or.inr (by rw [a,z,double])
    have part := ih Q qclosed leaves v
    have both := closed _ _ part.1 part.2
    rw [pack] at both
    exact both

#print axioms split

end CubicHallCompleteness
