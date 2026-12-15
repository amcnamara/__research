import Std

namespace OneSidedAlternatingAction

variable {I : Type} [DecidableEq I]

/-- The product of a matrix with the edge bivector on its right. -/
def onEdge (T : I → I → Bool) (i j r c : I) : Bool :=
  if c = i then T r j else if c = j then T r i else false

def alternating (M : I → I → Bool) : Prop :=
  (∀ r, M r r = false) ∧ (∀ r c, M r c = M c r)

def scalarAt (T : I → I → Bool) (i : I) : Prop :=
  ∀ r, T r i = if r = i then T i i else false

theorem edge {T : I → I → Bool} {i j : I} (hne : i ≠ j)
    (h : alternating (onEdge T i j)) :
    scalarAt T i ∧ scalarAt T j ∧ T i i = T j j := by
  have hji := Ne.symm hne
  refine ⟨?_, ?_, ?_⟩
  · intro r
    by_cases hi : r = i
    · simp [hi]
    by_cases hj : r = j
    · subst r
      simpa [onEdge, hji] using h.1 j
    simpa [onEdge, hi, hj, hji] using h.2 r j
  · intro r
    by_cases hj : r = j
    · simp [hj]
    by_cases hi : r = i
    · subst r
      simpa [onEdge, hne] using h.1 i
    simpa [onEdge, hi, hj] using h.2 r i
  · simpa [onEdge, hji] using h.2 i j

inductive Path (E : I → I → Prop) (a : I) : I → Prop where
  | start : Path E a a
  | step {x y : I} : Path E a x → E x y → Path E a y

theorem along {T : I → I → Bool} {E : I → I → Prop}
    (ok : ∀ i j, E i j → i ≠ j ∧ alternating (onEdge T i j))
    {a b : I} (p : Path E a b) : T a a = T b b := by
  induction p with
  | start => rfl
  | step _ h ih =>
    obtain ⟨hne, alt⟩ := ok _ _ h
    exact ih.trans (edge hne alt).2.2

#print axioms edge
#print axioms along

end OneSidedAlternatingAction
