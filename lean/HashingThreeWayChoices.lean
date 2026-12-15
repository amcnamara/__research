import Mathlib.Tactic

namespace HashingThreeWayChoices

def exactly (x y z : Bool) : Prop := x.toNat + y.toNat + z.toNat = 1

def gate (x y r s t c : Bool) : Prop :=
  exactly x r t ∧ exactly y s t ∧ exactly r s c

theorem nor_spec (x y r s t c : Bool) :
    gate x y r s t c ↔
      (r = (!x && y) ∧ s = (!y && x) ∧ t = !(x || y) ∧ c = (x == y)) := by
  cases x <;> cases y <;> cases r <;> cases s <;> cases t <;> cases c <;>
    simp [gate, exactly]

theorem anchor (a b c e : Bool) :
    (exactly e a b ∧ exactly e a c ∧ exactly e b c) ↔
      e = true ∧ a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp [exactly]

/-- In the affine hull the output is independent of both inputs. -/
theorem projected (x y r s t c : Bool) :
    (xor (xor x r) t = true ∧ xor (xor y s) t = true ∧ xor (xor r s) c = true) ↔
       (r = !(xor x t) ∧ s = !(xor y t) ∧ c = !(xor x y)) := by
  cases x <;> cases y <;> cases r <;> cases s <;> cases t <;> cases c <;> decide

theorem leaves (a b : ℕ) (h : 2^a ≤ 3^b) (u : 3^b < 2^(a+1)) :
    2^(a+1) ≤ 3^(b+1) ∧ 3^(b+1) < 2^(a+3) := by
  rw [pow_succ, pow_succ, show a+3=a+1+2 by omega, pow_add]
  have : 2^(a+1)>0 := by positivity
  norm_num
  omega

theorem singleton (x s : ℝ) (lower : 1/9 ≤ x) (upper : x ≤ 1/3)
    (second : x - x^2 ≤ s) : 2/27 ≤ s := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]

end HashingThreeWayChoices
