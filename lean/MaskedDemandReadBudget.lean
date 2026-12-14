import Std

namespace MaskedDemandReadBudget

/-- Size of the public set and three supplies of positions to use
in the simultaneous soundness estimate. -/
theorem anchorBudget (d K D H J u : Nat) (large : 66 ≤ d) (shape : D = 256*d)
    (small : 100*K < D) (anchors : J = K+1+d)
    (free : D = d+J+1+H) (round : 1000*u < 466*D+1000) :
    64*J < D ∧ u+2*K ≤ H ∧ u+1+K ≤ 128*d ∧ u+J+K ≤ 127*d := by
  omega

/-- The generating function uses one factor per raw digit and two
possible nonzero coefficients. -/
theorem generating : 65^32 < 2*64^32 := by decide

theorem sparseBudget (N m s d h : Nat) (shape : N = 256*d*m)
    (high : 100*s = 99*m) (size : 2048*h = N) :
    2*(8*h+2*h) ≤ 3*(d*s) := by
  have a : N = 256*(d*m) := by rw [shape,Nat.mul_assoc]
  have b : 100*(d*s) = 99*(d*m) := by
    rw [Nat.mul_left_comm, high, Nat.mul_left_comm d]
  omega

/-- Each row consumes its own observations. Repeated blocks are
counted repeatedly, making this only more conservative. -/
theorem manyReads {I : Type} (weight : I → Nat) (limit : Nat) (L : List I) :
    (L.filter fun i => decide (limit < weight i)).length*(limit+1) ≤
      (L.map weight).sum := by
  induction L with
  | nil => simp
  | cons i rest ih =>
    by_cases expensive : limit < weight i
    · simp only [List.filter_cons, decide_eq_true expensive, if_true, List.length_cons,
        List.map_cons, List.sum_cons, Nat.succ_mul]
      omega
    · simp [expensive]
      omega

theorem bounded {I : Type} (weight : I → Nat) (limit t : Nat) (L : List I)
    (fee : (L.map weight).sum < (t+1)*(limit+1)) :
    (L.filter fun i => decide (limit < weight i)).length ≤ t := by
  have h := Nat.lt_of_le_of_lt (manyReads weight limit L) fee
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

/-- Conditional cylinder counts. The factor for one row includes
all its queried coordinates, repeated addresses and contradictions. -/
theorem productCounts {I A : Type} (weight : I → Nat) (limit : Nat)
    (L : List I) (count : I → A → Nat) (left right : I → A)
    (light : ∀ i, weight i ≤ limit → ∀ x y, count i x = count i y)
    (same : ∀ i ∈ L.filter (fun i => decide (limit < weight i)), left i = right i) :
    (L.map fun i => count i (left i)).foldr Nat.mul 1 =
      (L.map fun i => count i (right i)).foldr Nat.mul 1 := by
  apply congrArg (fun l : List Nat => l.foldr Nat.mul 1)
  apply List.map_congr_left
  intro i hi
  by_cases test : limit < weight i
  · rw [same i (by simp [hi,test])]
  · exact light i (Nat.le_of_not_lt test) _ _

#print axioms anchorBudget
#print axioms generating
#print axioms sparseBudget
#print axioms manyReads
#print axioms bounded
#print axioms productCounts

end MaskedDemandReadBudget
