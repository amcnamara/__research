import Mathlib.Tactic

open Finset

namespace RareHerald

private theorem relabel {G X T : Type} [Fintype G] [Fintype X] [Fintype T]
    (s : G → X → X) (cost weight : X → ℝ) (avg : ℝ)
    (h : ∀ x, ∑ g, cost (s g x) = Fintype.card G * avg)
    (u : ∑ x, weight x = 1) (a : G → T → ℝ)
    (rows : ∀ g, ∑ t, a g t ^ 2 = ∑ x, weight x * cost (s g x)) :
    ∑ z : G × T, a z.1 z.2 ^ 2 = Fintype.card G * avg := by
  rw [Fintype.sum_prod_type]
  simp_rw [rows]
  rw [sum_comm]
  simp_rw [← mul_sum, h]
  rw [← sum_mul, u, one_mul]

/-- G relabels both input classes, T indexes controlled queries.
The squares are branch costs, d is the corresponding loss of progress. -/
theorem meanGap {G X Y T : Type} [Fintype G] [Fintype X] [Fintype Y] [Fintype T]
    [Nonempty G] (sx : G → X → X) (sy : G → Y → Y)
    (ax : X → ℝ) (ay : Y → ℝ) (wx : X → ℝ) (wy : Y → ℝ)
    (xbar ybar : ℝ)
    (hx : ∀ x, ∑ g, ax (sx g x) = Fintype.card G * xbar)
    (hy : ∀ y, ∑ g, ay (sy g y) = Fintype.card G * ybar)
    (ux : ∑ x, wx x = 1) (uy : ∑ y, wy y = 1)
    (a b d : G → T → ℝ) (gap : ℝ) (hgap : 0 ≤ gap)
    (one : ∀ g t, d g t ≤ 2 * a g t * b g t)
    (total : Fintype.card G * gap ≤ ∑ g, ∑ t, d g t)
    (left : ∀ g, ∑ t, a g t ^ 2 = ∑ x, wx x * ax (sx g x))
    (right : ∀ g, ∑ t, b g t ^ 2 = ∑ y, wy y * ay (sy g y)) :
    gap ^ 2 ≤ 4 * xbar * ybar := by
  have h : (Fintype.card G : ℝ) * gap ≤
      2 * ∑ z : G × T, a z.1 z.2 * b z.1 z.2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    calc
      _ ≤ ∑ g, ∑ t, d g t := total
      _ ≤ _ := by
        apply sum_le_sum
        intro g _
        rw [mul_sum]
        apply sum_le_sum
        intro t _
        simpa only [mul_assoc] using one g t
  have p : 0 < (Fintype.card G : ℝ) ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ p
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun z : G × T => a z.1 z.2)
    (fun z : G × T => b z.1 z.2)
  rw [relabel sx ax wx xbar hx ux a left, relabel sy ay wy ybar hy uy b right] at cs
  rw [← mul_pow]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  refine h2.trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left cs (by norm_num : (0:ℝ) ≤ 2 ^ 2)).trans_eq (by ring)

theorem twoPromises {G X Y T : Type} [Fintype G] [Fintype X] [Fintype Y] [Fintype T]
    [Nonempty G] (sx : G → X → X) (sy : G → Y → Y)
    (ax : X → ℝ) (ay : Y → ℝ) (wx : X → ℝ) (wy : Y → ℝ)
    (xbar ybar : ℝ)
    (hx : ∀ x, ∑ g, ax (sx g x) = Fintype.card G * xbar)
    (hy : ∀ y, ∑ g, ay (sy g y) = Fintype.card G * ybar)
    (ux : ∑ x, wx x = 1) (uy : ∑ y, wy y = 1)
    (a b d : G → T → ℝ) (gap : ℝ) (hgap : 0 ≤ gap)
    (one : ∀ g t, d g t ≤ 2 * a g t * b g t)
    (total : ∀ g, gap ≤ ∑ t, d g t)
    (left : ∀ g, ∑ t, a g t ^ 2 = ∑ x, wx x * ax (sx g x))
    (right : ∀ g, ∑ t, b g t ^ 2 = ∑ y, wy y * ay (sy g y)) :
    gap ^ 2 ≤ 4 * xbar * ybar := by
  apply meanGap sx sy ax ay wx wy xbar ybar hx hy ux uy a b d gap hgap one _ left right
  simpa using sum_le_sum (s := univ) (fun g _ => total g)

#print axioms meanGap
#print axioms twoPromises

end RareHerald
