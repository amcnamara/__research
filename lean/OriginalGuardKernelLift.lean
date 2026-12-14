/-!
Coordinate lift in lift_mask. For one input, row stores the selection
bit of a nonpivot row, its hyperplane bit and its evaluated right side.
The pivot hyperplane bit is one. The same selection is used at all inputs.
-/
namespace OriginalGuardKernelLift

structure Row where
  pick : Bool
  mask : Bool
  value : Bool

def sumBy (f : Row → Bool) : List Row → Bool
  | [] => false
  | r :: rs => (r.pick && f r) ^^ sumBy f rs

def change (p : Bool) (r : Row) := r.value ^^ (r.mask && p)

theorem add_pivot (a b c p w m : Bool) :
    ((a && (b ^^ (c && p))) ^^ (w ^^ (m && p))) =
      (((a && b) ^^ w) ^^ (((a && c) ^^ m) && p)) := by
  cases a <;> cases b <;> cases c <;> cases p <;> cases w <;> cases m <;> rfl

theorem lift_value (rs : List Row) (p : Bool) :
    sumBy (change p) rs = (sumBy Row.value rs ^^ (sumBy Row.mask rs && p)) := by
  induction rs with
  | nil => rfl
  | cons r rs h =>
    change ((r.pick && (r.value ^^ (r.mask && p))) ^^ sumBy (change p) rs) =
      (((r.pick && r.value) ^^ sumBy Row.value rs) ^^
        (((r.pick && r.mask) ^^ sumBy Row.mask rs) && p))
    rw [h]
    exact add_pivot _ _ _ _ _ _

theorem unique_pivot (rs : List Row) (c : Bool) :
    (sumBy Row.mask rs ^^ (c && true)) = false ↔ c = sumBy Row.mask rs := by
  cases c <;> cases sumBy Row.mask rs <;> decide

#print axioms add_pivot
#print axioms lift_value
#print axioms unique_pivot
end OriginalGuardKernelLift
