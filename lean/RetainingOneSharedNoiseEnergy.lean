import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RetainingOneSharedNoiseEnergy

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]

/-- Frequencies on the support of the local multiplier carry no
    weight here. Thus their total squared mass can be reused. -/
def energy (w : I → ℚ) (f : I → J → ℚ) : ℚ :=
  ∑ i, w i * ∑ j, (f i j)^2

def score (w : I → ℚ) (v : J → ℚ) (f g : I → J → ℚ) : ℚ :=
  ∑ i, w i * ∑ j, v j * f i j * g i j

theorem both (w : I → ℚ) (v : J → ℚ) (f g : I → J → ℚ) (r : ℚ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ j, r ≤ v j ∧ 0 ≤ v j ∧ v j ≤ 1) :
    r * energy w f ≤ score w v f f ∧
    -(energy w f + energy w g) ≤ 2 * score w v f g := by
  unfold energy score
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (hw i)
    rw [sq, ← mul_assoc]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hv j).1) (sq_nonneg (f i j))]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add, ← mul_neg, mul_left_comm (2:ℚ)]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := hv j
    linarith [mul_nonneg h.2.1 (sq_nonneg (f i j + g i j)),
      mul_nonneg (sub_nonneg.mpr h.2.2) (add_nonneg (sq_nonneg (f i j)) (sq_nonneg (g i j)))]

/-- For each changed local string the outside energy is charged by
    both of its endpoints. Translation permutes the whole budget. -/
theorem shift (e : A → ℚ) (q : A → ℚ) (σ : A ≃ A)
    (h : ∀ a, -(e a + e (σ a)) ≤ 2 * q a) :
    -(∑ a, e a) ≤ ∑ a, q a := by
  have u := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => h a)
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ e, ← Finset.mul_sum] at u
  linarith

/-- One template clause can switch between a block parity and
    a differing diagonal. The averaged signed factor is negative. -/
theorem bank (B T M r p : ℚ) (hB : 0 < B) (hM : 0 < M)
    (hr : 1 ≤ r) (hp : M*r ≤ p) (ht : M*T = B*(M-r-p)) :
    M*T ≤ -B := by
  have h : M-r-p ≤ -1 := by
    nlinarith
  rw [ht]
  linarith [mul_le_mul_of_nonneg_left h hB.le]

#print axioms both
#print axioms shift
#print axioms bank
end RetainingOneSharedNoiseEnergy
