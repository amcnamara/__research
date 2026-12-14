import Std

namespace FairLayerSidon

/-- The translate has at most one unordered pair at each nonzero difference.
The gap between powers of two is needed at four and five points. -/
theorem collision (n r : Nat) (pairs : n*n-n ≤ (2^r-1)*2) :
    4*(n*n) ≤ 9*2^r := by
  have rp : 0 < 2^r := Nat.pow_pos (by decide)
  by_cases h : n ≤ 3
  · have k := Nat.mul_le_mul_left n h
    rw [Nat.mul_comm n 3] at k
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with e|e|e|e <;> subst n <;> omega
  by_cases k : n ≤ 5
  · rcases (show n = 4 ∨ n = 5 by omega) with e | e
    · subst n
      have q : 3 ≤ r := by
        apply Nat.le_of_not_gt; intro hr
        have c : 2^r ≤ 4 :=
          Nat.pow_le_pow_right (n:=2) (j:=2) (by decide) (by omega)
        omega
      have c : 8 ≤ 2^r :=
        Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) q
      omega
    · subst n
      have q : 4 ≤ r := by
        apply Nat.le_of_not_gt; intro hr
        have c : 2^r ≤ 8 :=
          Nat.pow_le_pow_right (n:=2) (j:=3) (by decide) (by omega)
        omega
      have c : 16 ≤ 2^r :=
        Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) q
      omega
  have d := Nat.mul_le_mul_right (n-3) (show 6 ≤ n by omega)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm n 3] at d
  omega

theorem threeQuarters (n r : Nat) (pairs : n*n-n ≤ (2^r-1)*2)
    (three : 3 ≤ n) : 2 ≤ r ∧ 4*n ≤ 3*2^r := by
  have c := collision n r pairs
  have k := Nat.mul_le_mul_right n three
  constructor
  · apply Nat.le_of_not_gt; intro hr
    have q : 2^r ≤ 2 :=
      Nat.pow_le_pow_right (n:=2) (j:=1) (by decide) (by omega)
    omega
  · omega

#print axioms collision
#print axioms threeQuarters

end FairLayerSidon
