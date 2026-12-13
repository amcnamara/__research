import Std

namespace PrismParityWindow

/-- With the earlier selected centers still blocked, either the new center
    is blocked as well, or it has one vacancy for every occupancy. Erasing
    its six neighbors bounds the number of blocked sets by 63 per occupancy. -/
theorem next_count (blocked occupied total : Nat)
    (h : total = blocked + 2 * occupied)
    (e : blocked ≤ 63 * occupied) : 65 * blocked ≤ 63 * total := by
  omega

theorem product_bound (a : Nat → Nat)
    (h : ∀ j, 65 * a (j+1) ≤ 63 * a j) (n : Nat) :
    65^n * a n ≤ 63^n * a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = 65^n * (65 * a (n+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 65^n * (63 * a n) := Nat.mul_le_mul_left _ (h n)
      _ = 63 * (65^n * a n) := by ac_rfl
      _ ≤ 63 * (63^n * a 0) := Nat.mul_le_mul_left _ ih
      _ = 63^(n+1) * a 0 := by rw [Nat.pow_succ]; ac_rfl

theorem cutoff : 2000 * 63^23 < 999 * 65^23 ∧ 65^22 < 2 * 63^22 := by
  decide

/-- A maximal packing covers the marked set by balls of size at most 37. -/
theorem enough_marks (s k : Nat) (large : 815 ≤ s) (cover : s ≤ (1+6+6*5)*k) :
    23 ≤ k := by omega

/-- Width polynomial for the two-mark interval at summed low odds x/q.
    Clearing denominators gives 999(1+s)(48+125s) - 2000(23+100s). -/
theorem pair_width (x q : Int) :
    0 ≤ 124875*(x*x) - 27173*(x*q) + 1952*(q*q) := by
  have sq (t : Int) : 0 ≤ t*t := by
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -t := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg h' h'
  have a := sq (249750*x - 27173*q)
  have b := sq q
  have e : (249750*x-27173*q)*(249750*x-27173*q) =
      (249750*(249750*(x*x))-27173*(249750*(x*q)))-
      (27173*(249750*(x*q))-27173*(27173*(q*q))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    congr 2 <;> ac_rfl
  rw [e] at a
  omega

#print axioms next_count
#print axioms product_bound
#print axioms cutoff
#print axioms enough_marks
#print axioms pair_width

end PrismParityWindow
