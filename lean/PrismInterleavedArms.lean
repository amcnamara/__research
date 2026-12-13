import Std

namespace PrismInterleavedArms

-- t=n+1. W prefix lengths below t and from t through 2t-1.
-- Each pair lists ways with the outgoing destination vacant and occupied.
def shorter : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
      let (a,b) := shorter n
      (1 + 2*a, 2*(n+1) + 2*b)

def longer : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
      let (a,b) := longer n
      (a + 2^n, b + 2^(n+1))

theorem prefixes (n : Nat) :
    (shorter n).1 + 1 = 2^n ∧
    (shorter n).2 + 2*(n+1) + 2 = 2*2^(n+1) ∧
    (longer n).1 = 2^n ∧
    (longer n).2 + 1 = 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [shorter, longer, Nat.pow_succ] at *
    omega

theorem prices (n : Nat) :
    (shorter n).1 + (longer n).1 + 1 = 2^(n+1) ∧
    (shorter n).2 + (longer n).2 + 2*(n+1) + 3 = 3*2^(n+1) := by
  have h := prefixes n
  rw [Nat.pow_succ] at *
  omega

theorem growth (t : Nat) (h : 4 ≤ t) : 2*t+3 ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : t=3
    · subst t
      decide
    rw [Nat.pow_succ]
    omega

-- a,b are the two arm prices. q=2^t. The center is included in both totals.
theorem clean (t a b q : Nat) (ht : 4 ≤ t) (hq : q = 2^t)
    (ha : a+1=q) (hb : b+2*t+3=3*q) :
    q*q ≤ q+a*b ∧ 2*(q+a*b) ≤ 4*t+1+2*t*a+b*b ∧
    4*t+1+2*t*a+b*b ≤ 16*(q*q) := by
  have hg : 2*t+3 ≤ q := hq.symm ▸ growth t ht
  have h1 := Nat.mul_le_mul_left a (show q ≤ b by omega)
  have h2 : a*q+q=q*q := by rw [← Nat.succ_mul]; exact congrArg (fun x => x*q) ha
  have h3 := Nat.mul_le_mul_right b (show 2*a ≤ b by omega)
  rw [Nat.mul_assoc] at h3
  have h4 := Nat.mul_le_mul_right a (show 2 ≤ 2*t by omega)
  have h5 := Nat.mul_le_mul (show 2*t ≤ q by omega) (show a ≤ q by omega)
  have h6 := Nat.mul_le_mul (show b ≤ 3*q by omega) (show b ≤ 3*q by omega)
  rw [Nat.mul_mul_mul_comm, show 3*3=9 by decide] at h6
  have h7 := Nat.mul_le_mul_right q (show 1 ≤ q by omega)
  omega

theorem leakage (t r m h : Nat) (depth : r+6*(m+1)+h ≤ t) :
    2^h * (2^(r+2*(m+1)) * ((3*2^t) * (16*(2^t*2^t))^m)) ≤
      (2^t*2^t)^(m+1) := by
  have price := Nat.mul_le_mul_right (2^t) (show 3≤2^2 by decide)
  apply Nat.le_trans (Nat.mul_le_mul_left (2^h)
    (Nat.mul_le_mul_left (2^(r+2*(m+1))) (Nat.mul_le_mul_right _ price)))
  rw [show 16=2^4 by decide, ← Nat.pow_add, ← Nat.pow_add,
    ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
    ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_succ (t+t) m, Nat.add_mul 4]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms prefixes
#print axioms prices
#print axioms growth
#print axioms clean
#print axioms leakage

end PrismInterleavedArms
