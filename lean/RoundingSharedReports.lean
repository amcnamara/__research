import Mathlib

/-! Rounding at the original, unconditioned sector amplitude. -/
namespace RoundingSharedReports

theorem walshProduct {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → Quaternion ℝ) (g : β → Quaternion ℝ) :
    Quaternion.normSq (∑ i ∈ s, ∑ j ∈ t, f i * g j) =
      Quaternion.normSq (∑ i ∈ s, f i) * Quaternion.normSq (∑ j ∈ t, g j) := by
  rw [← map_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem averagedPhase (a b c d : ℂ) :
    ((star a*c + star a*d + star b*c + star b*d)/4) =
    star ((a+b)/2)*((c+d)/2) := by
  simp
  ring

/-- Terms with even exponent on the replaced entry in a centered expansion. -/
theorem evenContribution (a b m : ℝ) (u v n : ℕ) (h : 1 ≤ m) :
    a^(2*u)*b^(2*v)*n ≤ a^(2*u)*b^(2*v)*n*m := by
  rw [pow_mul, pow_mul b]
  exact le_mul_of_one_le_right (by positivity) h

theorem budget (l : ℕ) :
    24*((l:ℝ)+12) ≤ 4*2^(l+12 : ℕ) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [show l+1+12=l+12+1 by omega,pow_succ]
    push_cast
    linarith

theorem clippingLoss (l : ℕ) (a : ℝ) (ha : 1 ≤ a^2*2^l) :
    24*((l:ℝ)+12)/4^(l+12 : ℕ) ≤ a^2/1024 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (4:ℝ)*2^(l+12 : ℕ)*1024 := mul_le_mul_of_nonneg_right (budget l) (by norm_num)
    _ = (2:ℝ)^l*2^24 := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^l*2^24*(a^2*2^l) := le_mul_of_one_le_right (by positivity) ha
    _ = a^2*4^(l+12 : ℕ) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul,
          show 2*(l+12)=l+l+24 by omega,pow_add,pow_add]
      ring

theorem success (a e z b p : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (he : e^2 ≤ a^2/1024) (hz : a-2*e-a/4 ≤ b*z) (hp : z^2 ≤ p) :
    a^2/(4*b^2) ≤ p := by
  have small : e ≤ a/32 := by nlinarith
  have low : a/2 ≤ b*z := by linarith
  have sq := pow_le_pow_left₀ (by positivity) low 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg b)]

#print axioms walshProduct
#print axioms averagedPhase
#print axioms evenContribution
#print axioms budget
#print axioms clippingLoss
#print axioms success
end RoundingSharedReports
