import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Off-plane extras have error -1. Even admitting one on every scope
   cannot absorb a shift by four at a single target. -/
namespace DamagedPrimeTables
variable {G : Type} [AddCommGroup G] {p : ℕ}

def op (u v : G) (f : G → ZMod p) (i : G) := f i + f (i+u) - f (i+v)

theorem exchange (u v s t : G) (f : G → ZMod p) (i : G) :
    op u v (op s t f) i = op s t (op u v f) i := by
  simp only [op, add_right_comm i u s, add_right_comm i u t,
    add_right_comm i v s, add_right_comm i v t]
  ring

theorem no_shift (hp : 8 ≤ p) {u v s t i : G}
    (w z δ : G → ZMod p)
    (a b : G → ℕ) (ha : ∀ k, a k ≤ 1) (hb : ∀ k, b k ≤ 1)
    (hc : op u v δ i = 4)
    (first : ∀ k, op u v z k = op u v w k - a k)
    (second : ∀ k, op s t z k = op s t w k + δ k - b k) : False := by
  have e : ((b i + b (i+u) + a (i+t) : ℕ) : ZMod p) =
      ((4 + b (i+v) + a i + a (i+s) : ℕ) : ZMod p) := by
    have h := exchange u v s t z i
    have d := exchange u v s t w i
    unfold op at h d hc
    simp only [Nat.cast_add, Nat.cast_ofNat]
    have f0 := first i
    have f1 := first (i+s)
    have f2 := first (i+t)
    have g0 := second i
    have g1 := second (i+u)
    have g2 := second (i+v)
    unfold op at f0 f1 f2 g0 g1 g2
    linear_combination d - h + hc - f0 - f1 + f2 + g0 + g1 - g2
  have low : b i + b (i+u) + a (i+t) ≤ 3 := by
    have := hb i
    have := hb (i+u)
    have := ha (i+t)
    omega
  have high : 4 + b (i+v) + a i + a (i+s) ≤ 7 := by
    have := hb (i+v)
    have := ha i
    have := ha (i+s)
    omega
  have eq := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at eq
  omega

#print axioms no_shift
end DamagedPrimeTables
