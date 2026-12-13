import PrismSyndromeAnchorFilter

/-! Pairwise independent field samples. Counts are for a complete enumeration
of lines with multiplicity. No probabilistic primitive is assumed. -/
namespace PrismLineSample
open PrismSyndromeAnchorFilter

theorem quadratic (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
  rcases Nat.le_total x y with a | a
  · have h := Nat.mul_le_mul_right (y-x) a
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm y x] at h
    have b := Nat.mul_le_mul_left x a
    have c := Nat.mul_le_mul_right y a
    omega
  · have h := Nat.mul_le_mul_right (x-y) a
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm y x] at h
    have b := Nat.mul_le_mul_left y a
    have c := Nat.mul_le_mul_right x a
    rw [Nat.mul_comm y x] at b c
    omega

def hit (x : Nat) := if x = 0 then 0 else 1

theorem perLine (x t a : Nat) :
    2*a*(t*x) ≤ t*t*(x*x) + a*a*(hit x) := by
  by_cases z : x = 0
  · simp [z]
  have b := quadratic a (t*x)
  rw [show t*x*(t*x) = t*t*(x*x) by ac_rfl, Nat.add_comm, ← Nat.mul_assoc] at b
  simpa only [hit, if_neg z, Nat.mul_one] using b

theorem allLines (xs : List Nat) (t a : Nat) :
    2*a*(t*total xs id) ≤ t*t*total xs (fun x => x*x) + a*a*total xs hit := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have b := perLine x t a
    simp only [total, List.map_cons, List.sum_cons, id_eq, Nat.mul_add] at *
    omega

/-- Mean at least two and variance at most the mean. Every quantity is
unnormalized. Only a division by a strictly positive count is used. -/
theorem coverage (xs : List Nat) (t m s : Nat) (pos : 0 < t)
    (first : total xs id = m) (second : total xs (fun x => x*x) = s)
    (mean : 2*t ≤ m) (variance : t*s ≤ (m+t)*m) :
    2*t ≤ 3*total xs hit := by
  have all := allLines xs t (m+t)
  rw [first, second, Nat.mul_assoc t t, Nat.mul_assoc 2,
      Nat.mul_assoc (m+t) (m+t)] at all
  have v := Nat.mul_le_mul_left t variance
  rw [show t*((m+t)*m) = (m+t)*(t*m) by ac_rfl] at v
  have a : (m+t)*(t*m) ≤ (m+t)*((m+t)*total xs hit) := by omega
  have b := Nat.le_of_mul_le_mul_left a (show 0 < m+t by omega)
  have c := Nat.mul_le_mul_right (total xs hit) mean
  rw [Nat.add_mul] at b
  rw [Nat.mul_assoc] at c
  have d : m*(2*t) ≤ m*(3*total xs hit) := by
    rw [show m*(2*t) = 2*(t*m) by ac_rfl, show m*(3*total xs hit) = 3*(m*total xs hit) by ac_rfl]
    omega
  exact Nat.le_of_mul_le_mul_left d (by omega)

/-- After a hit, at least 63/64 of the arguments are nonroots.
A nonzero symbol is seen by exactly half the binary forms. -/
theorem binaryPrice (n h q w : Nat) (cover : 2*n ≤ 3*h)
    (roots : 63*(h*q) ≤ 64*(2*w)) : 21*(n*q) ≤ 64*w := by
  have c := Nat.mul_le_mul_right q cover
  rw [Nat.mul_assoc, Nat.mul_assoc] at c
  omega

#print axioms quadratic
#print axioms perLine
#print axioms allLines
#print axioms coverage
#print axioms binaryPrice
end PrismLineSample
