import Std.Tactic

namespace SortedSATLagRank

def mass (a b : Bool) : Int := if a && b then 1 else 0

def lossChange (a b c d e : Bool) :=
  mass a d + mass b e - mass a c - mass b d - mass c e

/-- Removing the middle bit of a five-position window only changes these pairs. -/
theorem remove_one : ∀ a b c d e : Bool,
    -2 ≤ lossChange a b c d e ∧ lossChange a b c d e ≤ 1 := by decide

theorem omit_charged {v h t : Nat} (hh : 0<h) (hv : h≤v) :
    t/h < (t+v)/h := by
  have step : (t+h)/h ≤ (t+v)/h :=
    (Nat.le_div_iff_mul_le hh).2 (Nat.le_trans (Nat.div_mul_le_self (t+h) h) (Nat.add_le_add_left hv t))
  rw [Nat.add_div_right _ hh] at step
  omega

#print axioms remove_one
#print axioms omit_charged
end SortedSATLagRank
