import TwoUnitPrismLayers

/- Exact real certificates for the two inequalities checked independently on
   512 rational intervals. The split points are 5/8 and 9/10. Substituting
   nonnegative homogeneous coordinates makes every coefficient nonnegative. -/
namespace UnitPrismPowerCaps

set_option maxHeartbeats 1600000

private noncomputable def line (t d : ℝ) :=
  (80*t^5+71*d^5)*(7*d+75*t)^5 - 100*d^5*(82*t)^5

private noncomputable def square (t d : ℝ) :=
  59*((82*d-75*t)^5+(7*t)^5)*d^10 - 20*(d^5+t^5)^2*(82*d-75*t)^5

private theorem lineLeft (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ line (5*b) (8*(a+b)) := by
  unfold line
  ring_nf
  positivity

private theorem lineRight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ line (5*a+8*b) (8*(a+b)) := by
  unfold line
  ring_nf
  positivity

private theorem squareLeft (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ square (9*b) (10*(a+b)) := by
  unfold square
  ring_nf
  positivity

private theorem squareRight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ square (9*a+10*b) (10*(a+b)) := by
  unfold square
  ring_nf
  positivity

theorem linearCap (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((82/7)*t / (1+(82/7-1)*t))^5 ≤ (4/5)*t^5+71/100 := by
  have cert : 0 ≤ line t 1 := by
    by_cases h : t ≤ 5/8
    · have b := lineLeft (1/8-t/5) (t/5) (by linarith) (by linarith)
      rw [show 5*(t/5)=t by ring, show 8*(1/8-t/5+t/5)=1 by ring] at b
      exact b
    · have b := lineRight ((1-t)/3) (1/8-(1-t)/3) (by linarith) (by linarith)
      rw [show 5*((1-t)/3)+8*(1/8-(1-t)/3)=t by ring,
          show 8*((1-t)/3+(1/8-(1-t)/3))=1 by ring] at b
      exact b
  unfold line at cert
  have hp : 0 < 1+(82/7-1)*t := by linarith
  rw [div_pow, div_le_iff₀ (pow_pos hp 5)]
  linarith only [cert]

theorem squareCap (t z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : t^5 ≤ z*(82/7-(82/7-1)*t)^5) :
    (1+t^5)^2 ≤ (59/20)*(1+z) := by
  have cert : 0 ≤ square t 1 := by
    by_cases ht0 : t ≤ 9/10
    · have b := squareLeft (1/10-t/9) (t/9) (by linarith) (by linarith)
      rw [show 9*(t/9)=t by ring, show 10*(1/10-t/9+t/9)=1 by ring] at b
      exact b
    · have b := squareRight (1-t) (1/10-(1-t)) (by linarith) (by linarith)
      rw [show 9*(1-t)+10*(1/10-(1-t))=t by ring,
          show 10*(1-t+(1/10-(1-t)))=1 by ring] at b
      exact b
  unfold square at cert
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < 82-75*t by linarith) 5)
  linarith only [cert,h]

#print axioms linearCap
#print axioms squareCap
end UnitPrismPowerCaps
