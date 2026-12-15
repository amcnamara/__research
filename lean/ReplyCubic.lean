import CoupledReplyLoss
import Mathlib.Tactic.LinearCombination

/-!
A cubic majorant after summing over Alice's possible full replies.
All variables in the scalar polynomial check are real. The second part
uses a frame on an arbitrary inner product space to bound the cubic sum.
The communication reduction and functional calculus are in the note.
-/

open Finset CoupledReplyLoss
open scoped RealInnerProductSpace

namespace ReplyCubic

private noncomputable def q (r d y : ℝ) : ℝ :=
  d*r^2*y^3*(y+2) + (-d^2+2*d*r+2*d-3*r^2-4*r-1)*y^2 +
  (1-d)*(r+1)^2*(2*y+1)

private noncomputable def slope (r d y : ℝ) : ℝ :=
  d*r^2*(4*y^3+6*y^2) + 2*(-d^2+2*d*r+2*d-3*r^2-4*r-1)*y +
  2*(1-d)*(r+1)^2

private noncomputable def R (r d y : ℝ) : ℝ :=
  (1-r*(y^2-1))^2*(1+d*(y^2-1))

private theorem residual (r d y : ℝ) :
    R r d y - y^2*(1+(1+2*r-d)*(1-y))^2 = (y-1)^2 * q r d y := by
  unfold q R
  ring

private theorem right (r d b : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hd' : d ≤ 2*r) (hb : 1 < b) (he : 1+(1+2*r-d)*(1-b) = 0)
    (hp : 0 ≤ 1-r*(b^2-1)) : 0 ≤ q r d b ∧ slope r d b ≤ 0 := by
  have hb2 : 0 ≤ b^2-1 := by nlinarith
  have hq : 0 ≤ q r d b := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < (b-1)^2 from sq_pos_of_pos (by linarith))
    rw [← residual, he]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    change 0 ≤ (1-r*(b^2-1))^2*(1+d*(b^2-1))
    exact mul_nonneg (sq_nonneg _) (by linarith [mul_nonneg hd hb2])
  refine ⟨hq, ?_⟩
  have hs : 2*(b-1)*q r d b + (b-1)^2*slope r d b =
      2*b*(1-r*(b^2-1))*(d-2*r-3*d*r*(b^2-1)) := by
    have h : 2*b*(1+(1+2*r-d)*(1-b))*(1+(1+2*r-d)*(1-2*b)) = 0 := by rw [he]; ring
    unfold q slope
    linear_combination -h
  have hz : 2*b*(1-r*(b^2-1))*(d-2*r-3*d*r*(b^2-1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hp)
      (by linarith [mul_nonneg (show 0 ≤ 3*d*r by positivity) hb2])
  apply nonpos_of_mul_nonpos_right _ (show 0 < (b-1)^2 from sq_pos_of_pos (by linarith))
  linarith only [hs, hz, mul_nonneg (show 0 ≤ 2*(b-1) by linarith) hq]

/-- Scalar comparison up to the point where the optimal second
weight vanishes. Here r = t/(1-2t), d = t/(1-1/K-t). -/
theorem majorant {r d b y : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hd' : d ≤ 2*r) (hd1 : d ≤ 1) (hb : 1 < b)
    (he : 1+(1+2*r-d)*(1-b) = 0) (hp : 0 ≤ 1-r*(b^2-1))
    (hy : 0 ≤ y) (hyb : y ≤ b) :
    y^2*(1+(1+2*r-d)*(1-y))^2 ≤ (1-r*(y^2-1))^2*(1+d*(y^2-1)) := by
  obtain ⟨hq, hs⟩ := right r d b hr hd hd' hb he hp
  have hq0 : 0 ≤ q r d 0 := by
    simp only [q]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg (r+1))]
  have hbp : 0 < b := by linarith
  have hk : 0 ≤ q r d y := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < b^2 by positivity)
    refine le_of_le_of_eq (show 0 ≤ q r d 0*(b-y)^2 + q r d b*y*(2*b-y) +
        (-slope r d b)*y*(b-y)*b + d*r^2*b^2*y*(b-y)^2*(y+2*b+2) from ?_) ?_
    · have h1 : 0 ≤ -slope r d b := by linarith
      have h2 : 0 ≤ b-y := by linarith
      have h3 : 0 ≤ 2*b-y := by linarith
      positivity
    · unfold q slope
      ring
  apply sub_nonneg.mp
  change 0 ≤ R r d y - _
  rw [residual]
  exact mul_nonneg (sq_nonneg _) hk

/-- Clearing the joint spectral denominator. y² = f/t and z = g/t. -/
theorem spectral {r d a b y z : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 2*r)
    (hd1 : d ≤ 1) (ha : a = 1+2*r-d) (hb : 1 < b)
    (he : 1+a*(1-b) = 0) (hp : 0 ≤ 1-r*(b^2-1))
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((1+a)^2-a*(a*y^2+z))*y^2*z ≤
      (a*y^2+z)*(1-r*(y^2-1))^2*(1+d*(y^2-1)) := by
  have ha0 : 0 < a := by linarith
  have hR : 0 ≤ 1+d*(y^2-1) := by
    nlinarith only [hd1, mul_nonneg hd (sq_nonneg y)]
  by_cases h : y ≤ b
  · have hP := majorant hr hd hd' hd1 hb (by rw [← ha]; exact he) hp hy h
    rw [← ha] at hP
    rw [mul_assoc (a*y^2+z)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP
      (show 0 ≤ a*y^2+z by positivity))
    apply sub_nonneg.mp
    refine le_of_le_of_eq (show 0 ≤ a*y^2*(z-y*(1+a-a*y))^2 by positivity) ?_
    ring
  · have h₁ : (1+a)^2 ≤ (a*y)^2 := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) ha0.le]
    have h₂ : (1+a)^2 - a*(a*y^2+z) ≤ 0 := by
      nlinarith only [h₁, mul_nonneg ha0.le hz]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg _)) hz) (by positivity)

/-- The actual one-qubit split has K=4, N=13. -/
theorem atThirteen {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a : ℝ := 411/385
    ((1+a)^2-a*(a*y^2+z))*y^2*z ≤
      (a*y^2+z)*(1-(1/11)*(y^2-1))^2*(1+(4/35)*(y^2-1)) := by
  intro a
  apply spectral (b := 796/411) _ _ _ _ _ _ _ _ hy hz <;> norm_num [a]

variable {I E F : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : I → E →ₗ[ℝ] F} {w : E} {y : I → E}

private theorem moments (h : Outcomes P w y) (t : ℝ) :
    (∑ i, ‖y i - t • w‖^2) = (∑ i, ‖y i‖^2) - 2*t + Fintype.card I*t^2 ∧
    (∑ i, ‖P i (y i - t • w)‖^2) =
      (∑ i, ‖P i (y i)‖^2) - 2*t*(∑ i, ‖y i‖^2) + t^2 := by
  have e (i : I) : ⟪P i (y i), P i w⟫ = ‖y i‖^2 := by
    rw [real_inner_comm, h.apply, real_inner_self_eq_norm_sq]
  constructor
  · simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, h.total, real_inner_self_eq_norm_sq, h.unit, sum_const, card_univ, nsmul_eq_mul]
    ring
  · simp only [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, e, h.frame, h.unit]
    ring

/-- The third moment of the normalised positive effects F i = (P i)* (P i).
v = 1/K for K outcomes. No two F i are required to commute. -/
theorem third (h : Outcomes P w y) (v : ℝ) (hv : (Fintype.card I : ℝ)*v = 1)
    (hv0 : 0 < v) :
    (∑ i, ‖P i (y i)‖^2) ≤ (1+v)*(∑ i, ‖y i‖^2) - v := by
  have h0 : (∑ i, (y i - v • w)) = 0 := by
    rw [sum_sub_distrib, h.total, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hv, one_smul, sub_self]
  have a := across P h.frame (fun i => y i - v • w)
  simp only [h0, zero_sub, map_neg, norm_neg, sum_sub_distrib] at a
  rw [(moments h v).1, (moments h v).2] at a
  rw [show (Fintype.card I : ℝ)*v^2 = v by rw [sq, ← mul_assoc, hv, one_mul]] at a
  have aux (B D : ℝ) (b : B ≤ ((Fintype.card I : ℝ)-1)*(D-B)) :
      B ≤ (1-v)*D := by
    have b' : (Fintype.card I : ℝ)*B ≤ ((Fintype.card I : ℝ)-1)*D := by linarith
    have b'' := mul_le_mul_of_nonneg_left b' hv0.le
    rw [← mul_assoc, mul_comm v, hv, one_mul, ← mul_assoc, mul_sub, mul_comm v, hv, mul_one] at b''
    exact b''
  have b := aux _ _ a
  linarith only [b]

theorem aggregate (h : Outcomes P w y) (v t : ℝ)
    (hv : (Fintype.card I : ℝ)*v = 1) (hv0 : 0 < v) :
    let k : ℝ := Fintype.card I
    (∑ i, (‖P i (y i - (1-t) • w)‖^2 + (1-v-2*t)*‖y i - (1-t) • w‖^2)) ≤
      (1-2*t)*(1-v-t)*(k-1-k*t) := by
  intro k
  rw [sum_add_distrib, ← Finset.mul_sum, (moments h (1-t)).1, (moments h (1-t)).2]
  let S : ℝ := ∑ i, ‖y i‖^2
  let T : ℝ := ∑ i, ‖P i (y i)‖^2
  have hT : T ≤ (1+v)*S - v := third h v hv hv0
  have hv' : k*v = 1 := hv
  dsimp only [S, T, k] at *
  linarith only [hT, hv', congrArg (fun a : ℝ => a*t) hv',
    congrArg (fun a : ℝ => a*t^2) hv']

/-- Calibration at thirteen names. The numerical hypothesis is the sum
of the spectral majorants, after multiplying by the common denominator.
The parameter U counts feedback strings. -/
theorem thirteen (h : Outcomes P w y) (hk : Fintype.card I = 4)
    (U s e : ℝ)
    (spectral :
      (1-2/13)*(1-2/13)*(1-1/4-1/13) *
      ((1/13)*(1+411/385)*s - (411/385)*((s+12*e)/13))
        ≤ U*(1/13)^2*∑ i, (‖P i (y i - (1-1/13 : ℝ) • w)‖^2 +
                    (1-1/4-2/13)*‖y i - (1-1/13 : ℝ) • w‖^2))
    (hu : 0 ≤ U) :
    s - (4932/385)*e ≤ U*(35/143) := by
  have q := aggregate h (1/4) (1/13) (by rw [hk]; norm_num) (by norm_num)
  dsimp at q
  rw [hk] at q
  have qe := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ U*(1/13)^2 by positivity)
  norm_num at spectral qe
  linarith only [spectral, qe]

theorem balanced (s e : ℝ) (hs : s ≤ 1)
    (h : s - (4932/385)*e ≤ 4*(35/143)) :
    35/42744 ≤ (1-s+e)/2 := by
  linarith

end ReplyCubic

#print axioms ReplyCubic.majorant
#print axioms ReplyCubic.spectral
#print axioms ReplyCubic.atThirteen
#print axioms ReplyCubic.third
#print axioms ReplyCubic.aggregate
#print axioms ReplyCubic.thirteen
#print axioms ReplyCubic.balanced
