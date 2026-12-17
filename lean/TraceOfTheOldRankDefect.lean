import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
Trace identities for a low-degree idempotent prediction on old address clauses.
Keep the two equation errors explicitly, so the identities precede any
substitution. The trace cycles only in the commutative polynomial ring.
-/

namespace TraceOfTheOldRankDefect
open Matrix
variable {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
local notation "M" => Matrix n n R

def H (P Q : M) := P + Q - 1
def D (P Q : M) := P - Q
def A (P Q : M) := -(D P Q * D P Q)
def E (P : M) := P * P - P

theorem defect (P Q : M) :
    H P Q * D P Q + D P Q * H P Q =
      E P - E Q + (E P - E Q) := by
  unfold H D E
  noncomm_ring

theorem energy (P Q : M) :
    P * Q + P * Q + (P * Q + P * Q) =
      (1 + A P Q + H P Q + (E P + E Q)) +
      (1 + A P Q + H P Q + (E P + E Q)) +
      (D P Q * H P Q - H P Q * D P Q) := by
  unfold H A D E
  noncomm_ring

omit [DecidableEq n] in
theorem cycle {X Z F : M} (comm : X * F = F * X) :
    trace (X * Z * F) = trace (Z * X * F) := by
  rw [mul_assoc X Z F, trace_mul_comm X (Z * F), mul_assoc Z F X, ← comm,
    mul_assoc Z X F]

theorem tail (P Q G : M) (comm : D P Q * G = G * D P Q) :
    2 * trace (H P Q * A P Q * G) =
    -(2 * trace ((E P - E Q) * D P Q * G)) := by
  have h := congrArg (fun T : M => trace (T * D P Q * G)) (defect P Q)
  dsimp only at h
  have c : trace (D P Q * H P Q * D P Q * G) =
      trace (H P Q * D P Q * D P Q * G) := by
    rw [mul_assoc (D P Q * H P Q) (D P Q) G, mul_assoc (H P Q * D P Q) (D P Q) G]
    apply cycle
    rw [mul_assoc (D P Q) G (D P Q), comm]
  simp only [add_mul, trace_add, c] at h
  unfold A
  rw [mul_neg, ← mul_assoc, neg_mul, trace_neg]
  rw [mul_neg, two_mul, two_mul, h]

theorem moment (P Q F G : M) (c : R)
    (commF : D P Q * F = F * D P Q) (commG : D P Q * G = G * D P Q)
    (split : F = c • (1 : M) + A P Q * G) :
    4 * trace (Q * F * P) =
      2 * trace ((1 + A P Q) * F) + 2 * c * trace (H P Q) +
      2 * trace ((E P + E Q) * F) - 2 * trace ((E P - E Q) * D P Q * G) := by
  have h := congrArg (fun T : M => trace (T * F)) (energy P Q)
  dsimp only at h
  simp only [add_mul, sub_mul, trace_add, trace_sub, cycle (Z := H P Q) commF, sub_self,
    add_zero] at h
  have t : trace (H P Q * F) = c * trace (H P Q) + trace (H P Q * A P Q * G) := by
    rw [split, mul_add, mul_smul_comm, mul_one, ← mul_assoc, trace_add, trace_smul, smul_eq_mul]
  rw [t] at h
  rw [trace_mul_cycle Q F P, add_mul, trace_add]
  have z := tail P Q G commG
  rw [sub_eq_add_neg, ← z]
  calc
    _ = trace (P * Q * F) + trace (P * Q * F) +
        (trace (P * Q * F) + trace (P * Q * F)) := by ring
    _ = _ := by rw [h, add_mul (E P) (E Q), trace_add]; ring

/-- A nonzero idempotent defect has mass at least the reciprocal
of its number of possible Fourier shifts. Compare this with the
upper bound after approximating the reciprocal by a polynomial. -/
theorem noMass {r w cost radius err mass score : ℝ}
    (hcost : 0 < cost) (hrad : 0 ≤ radius) (he : err < 1) (hw : r ≤ w)
    (small : r * err * (1 + radius) * cost < 2 * (1 - err))
    (lower : (1 - err) * mass ≤ (1 + radius) * score)
    (upper : 2 * score ≤ r + (1 - err) * (r - 2 * w))
    (gap : mass ≠ 0 → 1 ≤ mass * cost) : mass = 0 := by
  by_contra ne
  have a : 2 * score ≤ r * err := by nlinarith
  have b : 2 * (1 - err) * mass ≤ r * err * (1 + radius) := by
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + radius by linarith)]
  have c := mul_le_mul_of_nonneg_right b hcost.le
  have q := mul_le_mul_of_nonneg_left (gap ne) (show 0 ≤ 2 * (1 - err) by linarith)
  nlinarith

/-- The coefficient bound on the full squared skew norm is allowed
to grow with mass. It cancels against the positive mass gap. -/
theorem noMassWithOutliers {r w cost radius err mass score : ℝ}
    (hcost : 0 < cost) (hrad : 0 ≤ radius) (he : err < 1) (hw : r ≤ w)
    (small : 5 * r * err * cost < 2 * (1 - err))
    (lower : (1 - err) * mass ≤ (1 + radius) * score)
    (upper : 2 * score ≤ r + (1 - err) * (r - 2 * w))
    (gap : mass ≠ 0 → 1 ≤ mass * cost)
    (coeff : radius ≤ 4 * cost * mass) : mass = 0 := by
  refine noMass (cost := 5 * cost / (1 + radius))
    (by positivity) hrad he hw ?_ lower upper ?_
  · have g : 1 + radius ≠ 0 := by positivity
    have h : r * err * (1 + radius) * (5 * cost / (1 + radius)) =
        5 * r * err * cost := by
      rw [← mul_div_assoc, div_eq_iff g]
      ring
    rwa [h]
  · intro ne
    rw [← mul_div_assoc, le_div_iff₀ (show 0 < 1 + radius by positivity)]
    nlinarith [gap ne]

open Finset

omit [DecidableEq n] in
/-- The assignment x records absolute coefficients by shift and entry.
Composition on one starting vector only needs the convolution inequality.
The quotient phases may be arbitrary. -/
theorem convolution {G : Type} [Fintype G] [AddCommGroup G]
    (s : Finset G) (x : n → n → G → ℝ)
    (pos : ∀ i j g, 0 ≤ x i j g)
    (support : ∀ i j g, g ∉ s → x i j g = 0)
    (conv : ∀ i k g, x i k g ≤ ∑ j, ∑ b, x i j b * x j k (g - b))
    {mass : ℝ} (eq : mass = ∑ i, ∑ k, ∑ g, (x i k g)^2)
    (ne : mass ≠ 0) :
    1 ≤ mass * (s.card : ℝ) := by
  classical
  let l := fun i => ∑ j, ∑ b, (x i j b)^2
  let r := fun k => ∑ j, ∑ b, (x j k b)^2
  have col : ∑ k, r k = mass := by rw [eq]; exact sum_comm
  have row : ∑ i, l i = mass := eq.symm
  have bound (i k : n) (g : G) : (x i k g)^2 ≤ l i * r k := by
    have c := sum_mul_sq_le_sq_mul_sq univ (fun t : n × G => x i t.1 t.2)
      (fun t => x t.1 k (g - t.2))
    simp only [Fintype.sum_prod_type] at c
    have reindex (j : n) : ∑ b, (x j k (g-b))^2 = ∑ b, (x j k b)^2 :=
      (Equiv.subLeft g).sum_comp (fun b => (x j k b)^2)
    simp_rw [reindex] at c
    exact le_trans (pow_le_pow_left₀ (pos i k g) (conv i k g) 2) c
  have part (i k : n) : ∑ g, (x i k g)^2 ≤ s.card * (l i * r k) := by
    rw [← sum_subset (subset_univ s) (fun g _ hg => by simp [support i k g hg])]
    simpa [nsmul_eq_mul] using sum_le_sum (s := s) (fun g _ => bound i k g)
  have whole : mass ≤ s.card * (mass * mass) := by
    have tot := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun k _ => part i k))
    simpa only [← eq, ← mul_sum, ← sum_mul, row, col] using tot
  have h : 0 < mass := by
    refine lt_of_le_of_ne ?_ (Ne.symm ne)
    rw [eq]
    positivity
  apply le_of_mul_le_mul_left _ h
  rw [mul_one]
  exact le_trans whole (le_of_eq (by ring))

#print axioms convolution
#print axioms moment
#print axioms noMass
#print axioms noMassWithOutliers
end TraceOfTheOldRankDefect
