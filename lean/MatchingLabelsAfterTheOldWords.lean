import Std

namespace MatchingLabelsAfterTheOldWords

/-- A set in a Cartesian product in which each pair agrees on at least
    one coordinate lies on a single row or a single column. -/
theorem oneLine {I A B : Type} (x : I → A) (y : I → B)
    (shares : ∀ i j, x i = x j ∨ y i = y j) :
    (∀ i j, x i = x j) ∨ (∀ i j, y i = y j) := by
  classical
  by_cases all : ∀ i j, x i = x j
  · exact Or.inl all
  have n : ∃ i j, x i ≠ x j := by
    apply Classical.byContradiction
    intro hn
    exact all (fun i j => Classical.byContradiction fun h => hn ⟨i,j,h⟩)
  obtain ⟨a,b,hab⟩ := n
  have same : y a = y b := (shares a b).resolve_left hab
  have fixed (j : I) : y j = y a := by
    rcases shares j a with e | e
    · exact ((shares j b).resolve_left (fun f => hab (e.symm.trans f))).trans same.symm
    · exact e
  exact Or.inr (fun i j => (fixed i).trans (fixed j).symm)

def price (n : Nat) :=
  let r := 2*(n-12)/3
  max r (4 + (r+1)/2)

/-- At most one color class of leaves missed, at least eight universal
    vertices touched. This counts repeated questions too. -/
theorem lower {n x h t : Nat}
    (small : 3*x ≤ n-12+2)
    (leaves : n-12 ≤ x+h) (universal : 8+h ≤ 2*t) (queries : h ≤ t) :
    price n ≤ t := by
  dsimp [price]
  omega

/-- After h contacts, the residual nonmodal universal classes can
    be paired with at most one singleton. -/
theorem upper {n u a b c h j : Nat}
    (hn : 16 ≤ n) (hu : 12 ≤ u) (hu' : u ≤ 13)
    (sum : u+a+b+c=n) (bmax : b ≤ a) (cmax : c ≤ a)
    (contacts : h = max 1 (b+c)) (universal : j ≤ 8) :
    h+(j-h+1)/2 ≤ price n := by
  dsimp [price]
  omega

theorem fourteen {n : Nat} (hn : 16 ≤ n) : 5 ≤ price n := by
  dsimp [price]
  omega

theorem tail {n : Nat} (hn : 24 ≤ n) : price n = 2*(n-12)/3 := by
  dsimp [price]
  omega

#print axioms oneLine
#print axioms lower
#print axioms upper
#print axioms fourteen
#print axioms tail
end MatchingLabelsAfterTheOldWords
