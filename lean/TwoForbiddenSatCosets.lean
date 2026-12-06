import Std.Tactic

/-! The three affine tests of the nonzero cosets and the disjoint-slice counting
step used in the lower bound for common SAT characters. -/
namespace TwoForbiddenSatCosets

inductive Coset | a | b | c deriving DecidableEq

def coordinate : Coset → Bool × Bool
  | .a => (true, false)
  | .b => (false, true)
  | .c => (true, true)

/-- Each test is affine over the two quotient bits. -/
def test : Coset → Bool × Bool → Bool
  | .a, (_, y) => !y
  | .b, (x, _) => !x
  | .c, (x, y) => !(x ^^ y)

theorem test_at_center (r : Coset) : test r (false, false) = true := by
  cases r <;> rfl

theorem test_on_allowed (r s : Coset) : test r (coordinate s) = decide (r = s) := by
  cases r <;> cases s <;> rfl

/-- Quotient maps can depend arbitrarily on the whole selected point. -/
def slice (q : α → Coset) (s : Coset) (w : List α) : List α :=
  w.filter fun x => decide (q x = s)

theorem three_slice_lengths (q : α → Coset) (w : List α) :
    (slice q .a w).length + (slice q .b w).length + (slice q .c w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases h : q x <;> simp [slice, h] at * <;> omega

/-- The affine projection argument supplies the remaining simple-factor lower
bound in every joint coset, after the selected restrictions have been applied. -/
def allSlices (d : Nat) : List (α → Coset) → List α → Prop
  | [], w => d ≤ w.length
  | q :: qs, w => ∀ s : Coset, allSlices d qs (slice q s w)

theorem mixed_support_lower (d : Nat) (qs : List (α → Coset)) (w : List α)
    (lower : allSlices d qs w) : 3 ^ qs.length * d ≤ w.length := by
  induction qs generalizing w with
  | nil => simpa [allSlices] using lower
  | cons q qs ih =>
    have ha := ih _ (lower .a)
    have hb := ih _ (lower .b)
    have hc := ih _ (lower .c)
    have total := three_slice_lengths q w
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_right_comm (3 ^ qs.length) 3 d]
    omega

#print axioms test_at_center
#print axioms test_on_allowed
#print axioms mixed_support_lower

end TwoForbiddenSatCosets
