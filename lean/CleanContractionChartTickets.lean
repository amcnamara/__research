import Std

/-! Each entry counts equal original-edge copies in one class at a fixed old word.
A zero entry admits every minimizing interior filling of that word. -/
namespace CleanContractionChartTickets

def coverage : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 1 else 0) + coverage xs

theorem count_classes (xs : List Nat) : xs.length ≤ xs.sum + coverage xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [coverage] <;> omega

theorem some_clean (xs : List Nat) (d : Nat)
    (edges : xs.sum ≤ 3*d) (classes : 3*d < xs.length) : 0 < coverage xs := by
  have bound := count_classes xs
  omega

def accepted (ways tickets : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then ways*tickets else 0) + accepted ways tickets xs

theorem accepted_mass (xs : List Nat) (ways tickets : Nat) :
    accepted ways tickets xs = ways * (tickets * coverage xs) := by
  induction xs with
  | nil => simp [accepted, coverage]
  | cons x xs ih =>
    by_cases h : x = 0 <;>
      simp [accepted, coverage, h, ih, Nat.mul_add]

theorem reciprocal_coverage (xs : List Nat) (ways common : Nat)
    (multiple : coverage xs ∣ common) :
    accepted ways (common / coverage xs) xs = ways * common := by
  rw [accepted_mass, Nat.div_mul_cancel multiple]

#print axioms count_classes
#print axioms some_clean
#print axioms reciprocal_coverage
end CleanContractionChartTickets
