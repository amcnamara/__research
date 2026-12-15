import Mathlib

/-! Four direction upper bound and seed budgets for a fixed verifier mixer. -/
namespace FixedMixerProjection

def m (u : ℝ) := 2*u*(u+1)^2

theorem one (u t : ℝ) (hu : 0 ≤ u) (h : t ∈ Set.Icc (0:ℝ) 1) :
    m u*t ≤ -t^4 +(1+2*u+3*u^2)*t^2 + u^2*(1+2*u) := by
  obtain ⟨l,h⟩ := h
  unfold m
  linarith only [mul_nonneg (sq_nonneg (t-u))
    (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t+1+2*u by positivity))]

theorem tetrahedron (u a b c d : ℝ)
    (h : 0 < u) (hs : 3*u^2 = 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1)
    (two : a^2+b^2+c^2+d^2 = 2) (four : a^4+b^4+c^4+d^4 = 4/3) :
    a+b+c+d ≤ 1+3*u := by
  have pos : 0 < m u := by unfold m; positivity
  apply le_of_mul_le_mul_left _ pos
  have val : m u * (1+3*u) =
      -4/3 + (1+2*u+3*u^2)*2 + 4*u^2*(1+2*u) := by
    unfold m
    linear_combination (2/3+2*u+2*u^2)*hs
  rw [val]
  linarith only [one u a h.le ha,one u b h.le hb,one u c h.le hc,one u d h.le hd,four,congrArg (fun t : ℝ => (1+2*u+3*u^2)*t) two]

theorem nextMoment (d c : ℝ) (hd : 1 ≤ d) (low : 1 ≤ (2*d-1)*c^2) :
    1 ≤ (2*(d+1)-1)*(2*d*c/(2*d+1))^2 := by
  rw [div_pow, ← mul_div_assoc]
  have dpos : 0 < d := by linarith
  rw [le_div_iff₀ (by positivity)]
  have hp : 0 < 2*d+1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left low (sq_nonneg (2*d+1)),
    mul_nonneg hp.le (sq_nonneg c)]

theorem leakage (e u : ℝ) (hu : 0 ≤ u)
    (good : u ≤ e/8 + e/8 + e/8 + e/8) :
    u^2 + 4*(e^2/256) ≤ e^2 := by
  have p := pow_le_pow_left₀ hu good 2
  linarith [sq_nonneg e]

theorem variance {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    (∑ i, p i*x i)^2 ≤ ∑ i, p i*(x i)^2 := by
  let z := ∑ i, p i*x i
  have q : 0 ≤ ∑ i, (p i*(x i)^2 - (p i*x i)*(2*z) + p i*z^2) := by
    apply Finset.sum_nonneg
    intro i _
    linarith only [mul_nonneg (hp i) (sq_nonneg (x i-z))]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul,total] at q
  unfold z at q
  linarith

#print axioms one
#print axioms tetrahedron
#print axioms nextMoment
#print axioms leakage
#print axioms variance
end FixedMixerProjection
