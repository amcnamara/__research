namespace MixedChargeWeights

def point (p a b : Int) : Prop :=
  b % p = 0 ∨ ∃ i : Int, 0 ≤ i ∧ i < p ∧ (a+b*i)%p = 0

theorem p3 (a b : Int) : point 3 a b := by
  by_cases h : b%3 = 0
  · exact Or.inl h
  right
  have cases : a%3 = 0 ∨ (a+b*1)%3 = 0 ∨ (a+b*2)%3 = 0 := by
    have u : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
    have v : b%3 = 1 ∨ b%3 = 2 := by omega
    rcases u with u|u|u <;> rcases v with v|v <;> omega
  rcases cases with g|g|g
  · exact ⟨0, by decide, by decide, by omega⟩
  · exact ⟨1, by decide, by decide, g⟩
  · exact ⟨2, by decide, by decide, g⟩

theorem p5 (a b : Int) : point 5 a b := by
  by_cases h : b%5 = 0
  · exact Or.inl h
  right
  have cases : a%5 = 0 ∨ (a+b*1)%5 = 0 ∨ (a+b*2)%5 = 0 ∨
      (a+b*3)%5 = 0 ∨ (a+b*4)%5 = 0 := by
    have u : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 := by omega
    have v : b%5 = 1 ∨ b%5 = 2 ∨ b%5 = 3 ∨ b%5 = 4 := by omega
    rcases u with u|u|u|u|u <;> rcases v with v|v|v|v <;> omega
  rcases cases with g|g|g|g|g
  · exact ⟨0, by decide, by decide, by omega⟩
  · exact ⟨1, by decide, by decide, g⟩
  · exact ⟨2, by decide, by decide, g⟩
  · exact ⟨3, by decide, by decide, g⟩
  · exact ⟨4, by decide, by decide, g⟩

theorem zero (c : Int) (left : c%3 = 0) (right : c%5 = 0)
    (nz : c ≠ 0) : 15 ≤ c ∨ c ≤ -15 := by omega

def mid (a b : Int) := (10*a+6*b+7)%15-7

theorem centered (a b : Int) :
    -7 ≤ mid a b ∧ mid a b ≤ 7 ∧
    (mid a b-a)%3 = 0 ∧ (mid a b-b)%5 = 0 := by
  unfold mid
  omega

theorem markerCost (t u : Int) (small : -6 ≤ u ∧ u ≤ 6)
    (mixed : (u-t)%3 = 0 ∧ (u-2*t)%5 = 0) :
    ∃ x : Int, ((0 ≤ x ∧ x ≤ 13*t) ∨ (13*t ≤ x ∧ x ≤ 0)) ∧ (x+t)%15 = 0 := by
  by_cases plus : t ≥ 2
  · exact ⟨(-t)%15, by omega⟩
  by_cases minus : t ≤ -2
  · exact ⟨-(t%15), by omega⟩
  have cases : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases cases with rfl|rfl|rfl <;> exact ⟨0, by omega⟩

theorem difference (a b x y k s t : Int)
    (bits : 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1) (unit : t = 1 ∨ t = -1)
    (h : 0 ≤ x-a ∧ x-a ≤ 13) (eq : x-y = a-b)
    (c : (x-a+t*(s+k)-(if t=1 then 0 else 13)) % 3 = 0)
    (d : (y-b+t*(s+k)-(if t=1 then 0 else 13)) % 5 = 0) :
    k = s := by
  rcases unit with rfl | rfl <;> simp at c d <;> omega

#print axioms p3
#print axioms p5
#print axioms zero
#print axioms centered
#print axioms markerCost
#print axioms difference

end MixedChargeWeights
