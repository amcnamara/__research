import Std

/-! At one field column we compare a binary list candidate with the
    reference word. In a fiber of one varying form, the nonzero difference
    is balanced. Pair each zero with a one by flipping a fixed pivot.
    Use integer masses with a common denominator for each observed law.
    An erased point costs one, a wrong bit costs two. -/
namespace OneMissingFormAtThePair

structure Law where
  zero : Nat
  one : Nat
  erased : Nat

def mass (p : Law) := p.zero + p.one + p.erased

def pairCost (pq : Law × Law) : Nat :=
  2 * pq.1.one + pq.1.erased + 2 * pq.2.zero + pq.2.erased

theorem matched (p : Law) : pairCost (p, p) = 2 * mass p := by
  simp only [pairCost, mass]
  omega

/-- On whole active fibers, extra cost from inactive fibers is nonnegative. -/
theorem balanced (ps : List Law) (d extra : Nat)
    (h : ∀ p ∈ ps, mass p = d) :
    2 * (ps.length * d) ≤ extra + (ps.map (fun p => pairCost (p, p))).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul,
      List.map_cons, List.sum_cons, matched p, hp]
    omega

/-- With a common denominator, 7 times the mean cost per pair is at
    most 12 only if some ordered form pair has the indicated bias.
    Both sides of each pair must be probability measures of mass d. -/
theorem necessaryBias (pairs : List (Law × Law)) (d extra : Nat)
    (nonempty : pairs ≠ []) (h : ∀ pq ∈ pairs, mass pq.1 = d ∧ mass pq.2 = d)
    (fits : 7 * (extra + (pairs.map pairCost).sum) ≤ 12 * (pairs.length * d)) :
    ∃ pq ∈ pairs,
      2 * d + 7 * (pq.1.one + pq.2.zero) ≤ 7 * (pq.1.zero + pq.2.one) := by
  suffices found : ∃ pq ∈ pairs, 7 * pairCost pq ≤ 12 * d by
    obtain ⟨pq, hm, hc⟩ := found
    obtain ⟨ha, hb⟩ := h pq hm
    simp only [mass] at ha hb
    simp only [pairCost] at hc
    exact ⟨pq, hm, by omega⟩
  have alternative (zs : List (Law × Law)) :
      (∃ z ∈ zs, 7 * pairCost z ≤ 12 * d) ∨
      12 * (zs.length * d) + zs.length ≤ 7 * (zs.map pairCost).sum := by
    induction zs with
    | nil => exact Or.inr (by simp)
    | cons z zs ih =>
      by_cases hz : 7 * pairCost z ≤ 12 * d
      · exact Or.inl ⟨z, by simp, hz⟩
      rcases ih with ⟨x, hm, hx⟩ | tail
      · exact Or.inl ⟨x, List.mem_cons_of_mem z hm, hx⟩
      · right
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
        omega
  rcases alternative pairs with hit | fail
  · exact hit
  · have pos : 0 < pairs.length := by cases pairs <;> simp_all
    omega

/-- One explicit certificate of the gap in the exponential moment.
    Use exp(-1/7) ≤ 1 - 1/7 + 1/98. -/
theorem momentGap (costBound mean minimum : Nat)
    (h₁ : 7 * costBound ≤ 6 * minimum) (h₂ : minimum ≤ mean) :
    14 * costBound + minimum ≤ 13 * mean := by omega

theorem manyColumns (q L hits missed : Nat)
    (h₀ : 0 < L) (h₁ : 64 * L ≤ q)
    (h₂ : q ≤ 32 * hits) (h₃ : missed < L) :
    q ≤ 64 * (hits - missed) := by omega

#print axioms balanced
#print axioms necessaryBias
#print axioms momentGap
#print axioms manyColumns
end OneMissingFormAtThePair
