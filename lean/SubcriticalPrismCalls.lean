import Std

namespace SubcriticalPrismCalls

/-- Cleared bound 2b(1-b)/(1+2b) ≤ 27/100 for b=x/q. -/
theorem child_range (x q : Int) : 200*x*(q-x) ≤ 27*q*(q+2*x) := by
  have sq (t : Int) : 0 ≤ t*t := by
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -t := by omega
      have h'' := Int.mul_nonneg h' h'
      simpa only [Int.neg_mul_neg] using h''
  have h := sq (200*x-73*q)
  have k := sq q
  have e : (200*x-73*q)*(200*x-73*q) =
      (200*(200*(x*x))-73*(200*(x*q)))-(73*(200*(x*q))-73*(73*(q*q))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    congr 2 <;> ac_rfl
  rw [e] at h
  have e₁ : 200*x*(q-x) = 200*(x*q) - 200*(x*x) := by
    rw [Int.mul_sub]
    congr 1 <;> ac_rfl
  have e₂ : 27*q*(q+2*x) = 27*(q*q) + 54*(x*q) := by
    rw [Int.mul_add, show (54:Int) = 27*2 by decide]
    congr 1 <;> ac_rfl
  rw [e₁,e₂]
  omega

/-- The bound m(3/4)^(m-1) stops increasing once m≥3. -/
theorem mean_descendants (m : Nat) (hm : 1 ≤ m) :
    54*m*3^(m-1) ≤ 92*4^(m-1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 3 ≤ m
    · have hs : (m-1).succ = m := by omega
      have e3 : 3^m = 3^(m-1)*3 := by rw [←Nat.pow_succ, hs]
      have e4 : 4^m = 4^(m-1)*4 := by rw [←Nat.pow_succ, hs]
      simp only [Nat.succ_sub_one,e3,e4]
      calc
        _ = 54*((m+1)*3)*3^(m-1) := by ac_rfl
        _ ≤ 54*(m*4)*3^(m-1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 54*m*3^(m-1)*4 := by ac_rfl
        _ ≤ 92*4^(m-1)*4 := Nat.mul_le_mul_right _ (ih (by omega))
        _ = _ := by ac_rfl
    · have cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases cases with h|h|h <;> subst m <;> decide

#print axioms child_range
#print axioms mean_descendants

end SubcriticalPrismCalls
