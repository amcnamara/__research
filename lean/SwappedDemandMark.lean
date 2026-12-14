import Std

namespace SwappedDemandMark

/-- Public row subtraction keeps precisely one direction that depends on the mark. -/
theorem liveUnit (q u v a b z : Int) (field : q = 3 ∨ q = 5)
    (first : u % q = (a+z) % q) :
    ((v-u) % q = (b-a) % q) ↔ v % q = (b+z) % q := by
  rcases field with rfl|rfl <;> omega

/-- Source trits on the added all-ones word. The third clause term
is the sum of the three literals at x = b-1, with j negative literals. -/
theorem offset (b j u a : Int) (mark : 0 ≤ b ∧ b ≤ 1)
    (signs : 0 ≤ j ∧ j ≤ 3) (slot : 2 ≤ u ∧ u ≤ 14)
    (activation : a = 0 ∨ a = 10) :
    (b-u) % 15 ≠ 0 ∧ (2*b-1) % 15 ≠ 0 ∧ (b-6) % 15 ≠ 0 ∧
      (3*(b-1)+j*(3-2*b)+1+a) % 15 ≠ 0 := by
  have cases : b = 0 ∨ b = 1 := by omega
  rcases cases with rfl|rfl <;> omega

theorem intersection (h : Bool) (left right : Bool → Prop)
    (clean : ∀ b, left b ↔ b = h) (other : ∀ b, right b) :
    ∀ b, left b ∧ right b ↔ b = h := by
  intro b
  rw [clean, and_iff_left (other b)]

/-- Support after doubling the length. The hypotheses are the
block prices obtained on the first nonzero body. -/
theorem doublePrice (D m w : Nat) (cost :
      D*m < 16*(8192*w) ∨ 3*(D*m) < 400*(960*w)) :
    2*(D*m) < 262144*w := by
  omega

theorem anchors (D d K J H u : Nat) (size : D = 256*d)
    (large : 66 ≤ d) (hi : 2500*K < 19*D) (lo : 3*D ≤ 400*K)
    (count : J = K+1+d) (free : D = d+J+1+H) (round : 250*u < 119*D+250) :
    64*J < D ∧ 23*D ≤ 6400*(K-d) ∧ u+2*K ≤ H ∧
      u+1+K ≤ 128*d ∧ u+J+K ≤ 127*d := by
  omega

/-- A common denominator on the two finite experiments. Only the
good outputs earn a guarantee, and other executions may be arbitrary. -/
theorem gap (mass error0 error1 yes0 yes1 : Nat)
    (enough : 2*(error0+error1) < mass)
    (zero : 3*yes0 ≤ mass + 2*error0)
    (one : 2*mass ≤ 3*yes1 + 2*error1) :
    yes0 < yes1 := by omega

#print axioms liveUnit
#print axioms offset
#print axioms intersection
#print axioms doublePrice
#print axioms anchors
#print axioms gap

end SwappedDemandMark
