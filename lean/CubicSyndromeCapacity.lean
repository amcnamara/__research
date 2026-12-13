import Std

/-!
The projected short word has a symmetric cubic representation. This step
uses no normalization, promise on the diagonal, or block interpretation.
The counting argument bounding the support of two columns is separate.
-/

namespace CubicSyndromeCapacity

theorem diagonal {ι : Type} (T : ι → ι → ι → Bool)
    (swap : ∀ i j k, T i j k = T j i k)
    (tailSwap : ∀ i j k, T i j k = T i k j)
    (small : ¬∃ a b c d x y z, T x a b = true ∧ T y c d = true ∧ T z a b ≠ T z c d)
    (i j k : ι) :
    T i j k = (T i i i && T j j j && T k k k) := by
  have move {x y a b c d : ι} (hx : T x a b = true) (hy : T y c d = true) :
      T y a b = true := by
    cases h : T y a b
    · exact False.elim (small ⟨a,b,c,d,x,y,y,hx,hy,by rw [h, hy]; decide⟩)
    · rfl
  have rotate {x y z : ι} (h : T x y z = true) : T z x y = true := by
    rw [swap z x y, tailSwap x z y, h]
  have project {x y z : ι} (h : T x y z = true) : T x x x = true :=
    move (rotate (move (rotate h) h)) h
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [project h, project (rotate (rotate h)), project (rotate h)]
    rfl
  · simp only [Bool.and_eq_true]
    rintro ⟨⟨hi,hj⟩,hk⟩
    exact move (rotate (move (rotate (move hi hk)) hj)) hi

theorem cubeOrIndependent {ι : Type} (T : ι → ι → ι → Bool)
    (swap : ∀ i j k, T i j k = T j i k)
    (tailSwap : ∀ i j k, T i j k = T i k j) :
    (∀ i j k, T i j k = (T i i i && T j j j && T k k k)) ∨
      ∃ a b c d x y z, T x a b = true ∧ T y c d = true ∧ T z a b ≠ T z c d := by
  apply Or.symm
  exact (Classical.em _).elim Or.inl (fun h => Or.inr (diagonal T swap tailSwap h))

-- All lengths are integers. The binary scalar code has distance at least
-- 63/128. Two independent columns activate 3/2 times that many first slices.
theorem short {kb d minority weight cost : Nat}
    (positive : 0 < kb) (padding : 128*d ≤ kb) (near : 32*minority ≤ kb)
    (low : 8*cost ≤ kb + 8*d) (compare : weight ≤ cost + minority) :
    ¬ (3*63^3*kb ≤ 2*128^3*weight) := by
  omega

#print axioms diagonal
#print axioms cubeOrIndependent
#print axioms short

end CubicSyndromeCapacity
