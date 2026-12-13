import Std

namespace PrismSegmentMass

def bit (mask j : Nat) := mask / 2^j % 2

def legal (l mask : Nat) : Bool :=
  let a := bit mask 0
  let b := bit mask 1
  let c := bit mask 2
  let d := bit mask 3
  decide (l+a≤1 ∧ a+b≤1 ∧ b+c≤1 ∧ c+d≤1 ∧
          a≤c+d ∧ b≤l+a ∧ c≤a+b ∧ d≤b+c)

def ways (l r : Nat) :=
  ((List.range 16).filter fun mask => legal l mask && bit mask 3 == r).length

theorem transfer : ways 0 0=2 ∧ ways 0 1=0 ∧ ways 1 0=2 ∧ ways 1 1=1 := by
  decide +kernel

def row (l : Nat) : Nat → Nat × Nat
  | 0 => (1-l,l)
  | n+1 =>
    let (a,b) := row l n
    (a * ways 0 0 + b * ways 1 0, a * ways 0 1 + b * ways 1 1)

theorem chains (k : Nat) :
    row 0 k = (2^k,0) ∧ (row 1 k).1+2=2*2^k ∧ (row 1 k).2=1 := by
  obtain ⟨a,b,c,d⟩ := transfer
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨u,v,w⟩ := ih
    simp only [row,u,a,b,c,d,Nat.pow_succ,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
      Nat.zero_add,w]
    exact ⟨trivial,by omega,trivial⟩

theorem tipPrice (q t k : Nat) (chain : q = 2^k) (pos : 1 ≤ k)
    (yes : t+2=2*q) : 2*q^2 ≤ q^2+t^2 ∧ q^2+t^2 ≤ 5*q^2 := by
  have two : 2 ≤ q := by
    rw [chain]
    exact Nat.pow_le_pow_right (show 0<2 by decide) pos
  have lo : q*q ≤ t*t := Nat.mul_le_mul (by omega) (by omega)
  have hi : t*t ≤ 2*q*(2*q) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc,Nat.mul_left_comm q 2 q] at hi
  simp only [Nat.pow_two]
  omega

-- At most 2^(r+3g) boundary assignments, one arm contributing just one way.
theorem leak (r g m k a : Nat) (arms : m+1=2*g) (depth : r+5*g+a≤k) :
    2^a * (2^(r+3*g) * (2*2^k)^m) ≤ (2^k)^(2*g) := by
  rw [← arms,Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_add,← Nat.mul_assoc,
      ← Nat.pow_add,Nat.pow_succ,Nat.mul_comm ((2^k)^m)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms transfer
#print axioms chains
#print axioms tipPrice
#print axioms leak

end PrismSegmentMass
