import SafeFindSingleBan
import SafeFindSignal

/-! Both schedule codes and the rule are finite tables with polynomial
clocks. The schedule machines receive the unary width. -/
namespace SafeFind.Raw
open Strip

abbrev Timer := Machine.Table × Bound

def rawCount (c : Timer) (n : ℕ) := (Machine.call c.1 c.2 (serialize n)).length
def supply (c : Timer) (n : ℕ) := rawCount c n+1
def degree (c : Timer) (k : Bound) (n : ℕ) := min (rawCount c n) (bits (k.eval n))

theorem raw_code (c : Timer) : Prog (rawCount c) :=
  Prog.length ((Machine.call_code c.1 c.2).seq serial_code)

theorem supply_code (c : Timer) : Prog (supply c) := (raw_code c).plus Prog.lit

theorem degree_code (c : Timer) (k : Bound) : Prog (degree c k) := by
  let x := raw_code c
  let y := bits_code.seq k.program
  unfold degree
  simp only [min_def]
  simpa only [decide_eq_true_eq] using Prog.test (x.le y) x y

theorem degree_bound (c : Timer) (k : Bound) :
    Limited (fun n => 2^degree c k n) := by
  refine ⟨2*(k+1),fun n => ?_⟩
  exact (Nat.pow_le_pow_right (by decide : 0<2) (min_le_right ..)).trans (bits_pow _).2

/-- The clipping is inactive for any schedule with the stated majorant. -/
theorem unclipped {c : Timer} {k : Bound}
    (limit : ∀ n, 2^rawCount c n ≤ k.eval n) : degree c k = rawCount c := by
  funext n
  apply min_eq_left
  by_contra h
  have big := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_ge h)
  have := (big.trans (limit n))
  have := (bits_pow (k.eval n)).1
  omega

#print axioms degree_code
end SafeFind.Raw
