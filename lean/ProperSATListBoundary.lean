import Std.Tactic

/-! Enabled triples on the two signed address rows for each old support. -/
namespace ProperSATListBoundary

def available (left : Bool) : List Bool → List Bool
  | [] => [left]
  | right :: rest => (left && !right) :: available right rest

theorem full_cube_yes (ys : List Bool) : true ∈ available true ys := by
  induction ys with
  | nil => simp [available]
  | cons b bs ih => cases b <;> simp [available, ih]

theorem false_tail (n : Nat) :
    available false (List.replicate n false) = List.replicate (n+1) false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, available, ih]

theorem first_true (n : Nat) :
    available true (List.replicate n false) = true :: List.replicate n false := by
  cases n with
  | zero => rfl
  | succ n => simp [List.replicate_succ, available, false_tail]

theorem unary_prefix (a b : Nat) :
    available true (List.replicate a true ++ List.replicate b false) =
    List.replicate a false ++ true :: List.replicate b false := by
  induction a with
  | zero => simpa only [List.replicate_zero, List.nil_append] using first_true b
  | succ a ih => simp [List.replicate_succ, available, ih]

#print axioms full_cube_yes
#print axioms unary_prefix
end ProperSATListBoundary
