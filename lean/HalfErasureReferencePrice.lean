import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HalfErasureReferencePrice

/-- A bad active answer includes erasure. On the blank branch any
non-erasure is wrong 31 times in 32. -/
theorem conditionalErrors {bad blank : ℝ}
    (correct : 1/2 - 1/10^9 ≤ (1-bad)/2 + blank/64)
    (wrong : 31*blank/64 ≤ 1/10^9) :
    bad ≤ 21/10^10 ∧ blank ≤ 21/10^10 ∧
    (bad+blank)/2 ≤ 21/10^10 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Charge the selected orientation, one of 32 active words, and the
rank-16 payload. The discriminator uses the average 64-way PGM bound. -/
theorem oneWay {bad blank err root pgm d : ℝ}
    (b : bad ≤ 21/10^10) (q : blank ≤ 21/10^10)
    (e : err ≤ max (2*32*16*bad) (2*blank))
    (sqrt : root^2 = err)
    (discriminate : 1-63*(2*root) ≤ pgm)
    (send : pgm ≤ d^2/64) (d0 : 0 ≤ d) : 7 < d := by
  have bound : err ≤ (3/2000:ℝ)^2 :=
    e.trans (max_le (by linarith) (by linarith))
  have sm : root ≤ (3/2000:ℝ) := by nlinarith
  by_contra! small
  nlinarith only [sm, discriminate, send, mul_le_mul_of_nonneg_right small d0, small]

/-- Reweight the 32 active and one idle state before counting forward
dimensions with feedback. -/
theorem feedback {bad blank d : ℝ} (b : bad ≤ 21/10^10) (q : blank ≤ 21/10^10)
    (send : (32*(1-bad) + (1-blank))/33 ≤ d^2/33)
    (d0 : 0 ≤ d) : 5 < d := by
  by_contra! small
  nlinarith only [b, q, send, mul_le_mul_of_nonneg_right small d0, small]

/-- Unnormalized leakage of a retained state of weight p. The two
trace errors pay for the state replacement and for recentering. -/
theorem separated {p good wrong privateCost fit d : ℝ}
    (recover : good ≤ 2*fit + wrong/31 +
      d^2*(p/32 + privateCost + 2*fit))
    (target : 31*p/32 ≤ good)
    (cost : privateCost + 3*fit + wrong/31 ≤ p/256)
    (p0 : 0 < p) (e0 : 0 ≤ privateCost) (f0 : 0 ≤ fit)
    (w0 : 0 ≤ wrong) (d0 : 0 ≤ d) : 5 < d := by
  by_contra! small
  have price : d^2 ≤ 25 := by nlinarith
  linarith only [recover, target, cost, p0, e0, f0, w0,
    mul_le_mul_of_nonneg_right price
      (show 0 ≤ p/32 + privateCost + 2*fit by linarith)]

#print axioms conditionalErrors
#print axioms oneWay
#print axioms feedback
#print axioms separated
end HalfErasureReferencePrice
