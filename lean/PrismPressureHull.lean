import Mathlib.Tactic
import Mathlib.Analysis.Convex.Mul

namespace PrismPressureHull

/-- A normalized vacancy with two admissible extremal messages can be
    replaced by the worse endpoint in the graphical product bound. -/
private theorem pow_blend {x u v t : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : x ≤ t*u + (1-t)*v) (s : ℕ) :
    x^s ≤ t*u^s + (1-t)*v^s := by
  apply le_trans (pow_le_pow_left₀ hx h s)
  simpa only [smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) s).2
      (show u ∈ Set.Ici (0:ℝ) from hu) (show v ∈ Set.Ici (0:ℝ) from hv)
      ht (sub_nonneg.mpr ht') (by ring : t + (1-t) = 1)

noncomputable def price (a b x y : ℝ) (s : ℕ) : ℝ :=
  a*(x+y)^s+b*x^s

theorem replace_child {x y u v p q t a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : x ≤ t*u + (1-t)*p) (h₁ : y ≤ t*v + (1-t)*q) (s : ℕ) :
    price a b x y s ≤ max (price a b u v s) (price a b p q s) := by
  have H := pow_blend (add_nonneg hx hy) (add_nonneg hu hv) (add_nonneg hp hq)
    ht ht' (by linarith) s
  have J := pow_blend hx hu hp ht ht' h₀ s
  set m := max (price a b u v s) (price a b p q s)
  have L : price a b u v s ≤ m := le_max_left _ _
  have R : price a b p q s ≤ m := le_max_right _ _
  unfold price at L R ⊢
  have hlt := sub_nonneg.mpr ht'
  linear_combination a*H + b*J + t*L + (1-t)*R

set_option maxRecDepth 3200 in
/-- The average-degree test once the nonempty two-core bound holds. -/
theorem density {t g c z : ℝ} {m e : ℕ}
    (ht : 0 < t) (hg : 1 ≤ g) (hc : 0 < c) (hz : 0 ≤ z)
    (hh : 449*m ≤ 200*e)
    (coeff : t^200 ≤ g^449*c^200)
    (core : z*g^e ≤ t^m) :
    z ≤ c^m := by
  have hg' : 0 < g := by linarith
  have hp : z^200 * g^(449*m) ≤ (c^m)^200 * g^(449*m) := calc
    _ ≤ z^200 * g^(200*e) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hh) (pow_nonneg hz 200)
    _ = (z*g^e)^200 := by rw [mul_comm 200 e, pow_mul, mul_pow]
    _ ≤ (t^m)^200 := pow_le_pow_left₀ (mul_nonneg hz (pow_nonneg hg'.le _)) core _
    _ = (t^200)^m := by rw [← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ (g^449*c^200)^m := pow_le_pow_left₀ (pow_nonneg ht.le _) coeff _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 200 m, mul_comm]
  exact le_of_not_gt fun h =>
    (not_lt.mpr (le_of_mul_le_mul_right hp (by positivity))) (pow_lt_pow_left₀ h
      (by positivity) (by decide))

#print axioms replace_child
#print axioms density

end PrismPressureHull
