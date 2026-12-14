import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ReloadedScan

variable {X : Type} [Fintype X]

def avg (B : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ y, B x y * f y

noncomputable def lazyAvg (B : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  (f x + avg B f x)/2

variable (B : X → X → ℝ) (f : X → ℝ)
    (pos : ∀ i j, 0 ≤ B i j) (rows : ∀ i, ∑ j, B i j = 1)

include pos rows

theorem square (x : X) :
    avg B f x ^ 2 ≤ avg B (fun y => f y ^ 2) x := by
  have h : 0 ≤ ∑ y, B x y * (f y - avg B f x)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pos x i) (sq_nonneg _))
  have eq : (∑ y, B x y * (f y - avg B f x)^2) =
      avg B (fun y => f y ^ 2) x - 2*avg B f x * avg B f x +
        (∑ y, B x y) * avg B f x^2 := by
    unfold avg
    rw [show 2 * (∑ y, B x y * f y) * (∑ y, B x y * f y) =
        (∑ y, B x y * f y) * (2 * (∑ y, B x y * f y)) by ring]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [eq, rows x] at h
  nlinarith only [h]

theorem one (x : X) :
    lazyAvg B f x ^ 2 ≤ lazyAvg B (fun y => f y ^ 2) x := by
  unfold lazyAvg
  nlinarith only [sq_nonneg (f x - avg B f x), square B f pos rows x]

/-- Two coherent advances, keeping the work. Compare against
    weights one half on B, three on BP and three halves on I. -/
theorem two (x : X) :
    lazyAvg B (fun y => (2 * lazyAvg B f y - f x)^2) x ≤
      avg B (fun y => f y ^ 2) x / 2 +
      3 * avg B (lazyAvg B (fun y => f y ^ 2)) x +
      3 * f x ^ 2 / 2 := by
  have first : (2 * lazyAvg B f x - f x)^2 ≤ avg B (fun y => f y ^ 2) x := by
    rw [show 2 * lazyAvg B f x - f x = avg B f x by unfold lazyAvg; ring]
    apply square B f pos rows x
  have other : avg B (fun y => (2 * lazyAvg B f y - f x)^2) x ≤
      6 * avg B (lazyAvg B (fun y => f y ^ 2)) x + 3 * f x ^ 2 := by
    have h : (∑ y, B x y * (2 * lazyAvg B f y - f x)^2) ≤
        ∑ y, B x y * (6 * lazyAvg B (fun z => f z ^ 2) y + 3 * f x ^ 2) := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pos x y)
      nlinarith only [one B f pos rows y, sq_nonneg (lazyAvg B f y + f x)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, rows x, one_mul] at h
    unfold avg
    rw [Finset.mul_sum]
    simpa only [mul_left_comm (B x _) (6:ℝ)] using h
  change ((2 * lazyAvg B f x - f x)^2 +
      avg B (fun y => (2 * lazyAvg B f y - f x)^2) x) / 2 ≤ _
  linarith only [first,other]

omit pos rows in
/-- Reuse the same envelope for arbitrary controller-dependent splitting
    between holding and a stochastically dominated move. -/
theorem charge (stay advance v z : X → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hs : ∀ x, 0 ≤ stay x) (ha : ∀ x, 0 ≤ advance x)
    (hz : ∀ x, 0 ≤ z x) (wait : ∀ x, z x ≤ v x)
    (go : ∀ x, avg B z x ≤ v x) :
    (∑ y, (stay y + L * ∑ x, B x y * advance x) * z y) ≤
      L * ∑ x, (stay x + advance x) * v x := by
  calc
    _ = ∑ x, (stay x * z x + L * advance x * avg B z x) := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [avg, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hp : 0 ≤ L := by linarith
      have h1 := mul_le_mul_of_nonneg_left (wait x) (hs x)
      have h2 := mul_le_mul_of_nonneg_left (go x) (mul_nonneg hp (ha x))
      have h3 := mul_le_mul_of_nonneg_right hL
        (mul_nonneg (hs x) ((hz x).trans (wait x)))
      linarith

#print axioms charge
#print axioms square
#print axioms one
#print axioms two
end ReloadedScan
