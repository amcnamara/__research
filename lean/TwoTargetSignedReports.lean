import Mathlib

/-! Scalar Walsh coefficients on the two shared signed reports. -/
namespace TwoTargetSignedReports
open Complex

def dot (a b : ℂ) := a.re*b.re+a.im*b.im

theorem walsh (e a b c : ℂ) (p : normSq (e+a+b+c) = 1)
    (q : normSq (e-a+b-c) = 1) (r : normSq (e+a-b-c) = 1)
    (s : normSq (e-a-b+c) = 1) :
    dot a b + dot e c = 0 ∧ dot a c + dot e b = 0 ∧ dot b c + dot e a = 0 ∧
    normSq e + normSq a + normSq b + normSq c = 1 := by
  simp [dot, normSq_apply] at *
  constructor
  · linear_combination (p-q-r+s)/8
  constructor
  · linear_combination (p+q-r-s)/8
  constructor
  · linear_combination (p-q+r-s)/8
  · linear_combination (p+q+r+s)/4

theorem dotBound (e a : ℂ) (he : normSq e ≤ (1/12:ℝ)^2)
    (ha : normSq a ≤ 1) : |dot e a| ≤ 1/12 := by
  have id : (dot e a)^2 + (e.re*a.im - e.im*a.re)^2 = normSq e * normSq a := by
    simp only [dot,normSq_apply]
    ring
  have g := mul_le_mul he ha (normSq_nonneg _) (by norm_num)
  have h : (dot e a)^2 ≤ (1/12:ℝ)^2 := by
    nlinarith only [g,id,sq_nonneg (e.re*a.im - e.im*a.re)]
  have u := sq_le_sq.mp h
  rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/12)] at u

theorem planar (a b c : ℂ) :
    normSq a * normSq b * normSq c +
      2*dot a b*dot a c*dot b c =
      normSq a * (dot b c)^2 + normSq b * (dot a c)^2 +
      normSq c * (dot a b)^2 := by
  simp only [dot, normSq_apply]
  ring

private theorem sqbound (x : ℝ) (h : |x| ≤ 1/12) :
    x^2 ≤ (1/12:ℝ)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/12)])

theorem smallArm (a b c : ℂ) (u : |dot a b| ≤ 1/12) (v : |dot a c| ≤ 1/12)
    (w : |dot b c| ≤ 1/12) :
    normSq a ≤ 1/6 ∨ normSq b ≤ 1/6 ∨ normSq c ≤ 1/6 := by
  by_contra! bad
  obtain ⟨sa,sb,sc⟩ := bad
  have d : |dot a b * dot a c * dot b c| ≤ (1/12:ℝ)*(1/12)*(1/12) := by
    rw [abs_mul,abs_mul]; gcongr
  have low := (abs_le.mp d).1
  have f (x y z t : ℝ) (x0 : 1/6 < x) (y0 : 1/6 < y) (z0 : 1/6 < z)
      (t0 : |t| ≤ 1/12) : 4*x*t^2 < x*y*z := by
    have xy : (1/6:ℝ)*(1/6) < y*z :=
      by gcongr
    have g := mul_lt_mul_of_pos_left
      (show 4*t^2 < y*z from by linarith only [xy,sqbound t t0]) (show 0<x by linarith)
    linarith only [g]
  have strict : (1/6:ℝ)*(1/6)*(1/6) < normSq a * normSq b * normSq c := by
    gcongr
  linarith only [low,strict,planar a b c,f _ _ _ _ sa sb sc w,
    f _ _ _ _ sb sa sc v,f _ _ _ _ sc sa sb u]

theorem mixedCost (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (total : p+q+r+s=1)
    (case1 : 541/1152 ≤ p ∨ (15/32 ≤ p ∧ q ≤ 181/1152)) :
    (Real.sqrt p + Real.sqrt q + Real.sqrt r + Real.sqrt s)^2 / 4 ≤
      94742/100000 := by
  have bound (x : ℝ) (h : 0 ≤ x) (v : ℝ) :
      2*v*Real.sqrt x ≤ x+v^2 := by nlinarith [Real.sq_sqrt h,sq_nonneg (v-Real.sqrt x)]
  have top : Real.sqrt p + Real.sqrt q + Real.sqrt r + Real.sqrt s ≤ 19467/10000 := by
    rcases case1 with h | ⟨u,v⟩
    · linarith only [total,h,bound p hp (137/200),bound q hq (21/50),
        bound r hr (21/50),bound s hs (21/50)]
    · linarith only [total,u,v,bound p hp (137/200),bound q hq (99/250),
        bound r hr (433/1000),bound s hs (433/1000)]
  have h := pow_le_pow_left₀ (by positivity) top 2
  linarith only [h]

theorem verified :
    (94742:ℝ)/100000 + 1/3000 < (66 + 2 * Real.sqrt 765)/128 := by
  have h := Real.le_sqrt_of_sq_le (x := (27657:ℝ)/1000)
    (y := (765:ℝ)) (by norm_num)
  linarith

theorem sharedThree (t u q : ℝ) (ht : 0 ≤ t) (ht2 : t^2 ≤ 1/6)
    (hu : 0 ≤ u) (delta : u ≤ t+1/12+1/12)
    (paid : q ≤ 3/32 + (t^2+u^2)/8) : q ≤ 181/1152 := by
  have ht' : t ≤ 5/12 := by nlinarith
  have hu' := pow_le_pow_left₀ hu (show u ≤ 7/12 by linarith) 2
  linarith

#print axioms sharedThree
#print axioms walsh
#print axioms dotBound
#print axioms planar
#print axioms smallArm
#print axioms mixedCost
#print axioms verified
end TwoTargetSignedReports
