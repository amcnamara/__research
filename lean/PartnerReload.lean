import OrderedSweepProjection
import Mathlib.Tactic.Linarith

namespace PartnerReload

-- For every fixed pair of arc partner and old spectator, the site
-- can be the partner or one of its N one-bit neighbors.  The row out
-- includes the second walk, its work record and a passing projection.
theorem raw_bound {N : ℕ} {R X Y : Type} [Fintype R] [Fintype Y]
    (word : Y → Fin (N+1) → X) (amp : Y → Fin (N+1) → ℂ)
    (out : R → X → ℂ) :
    (∑ y, ∑ r, Complex.normSq (∑ i, out r (word y i) * amp y i)) ≤
    (↑(N+1 : ℕ) : ℝ) * ∑ y, ∑ i, Complex.normSq (amp y i) *
      ∑ r, Complex.normSq (out r (word y i)) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (N+1)))
    (t := Finset.univ (α := R))]
  apply Finset.sum_le_sum
  intro r _
  have step := OrderedSweepProjection.projected_coverage
    (fun (i : Fin (N+1)) (_ : Unit) => out r (word y i) * amp y i) ()
  simpa only [map_mul, Fintype.sum_unique, Fintype.card_fin, Finset.mul_sum,
    mul_comm, mul_assoc, mul_left_comm] using step

-- Only scalar premises about two projections on one isolated check.
-- a is the norm of the first excited component, d the projector gap,
-- b the final excited norm after an arbitrary physical time.
theorem separated (a d b : ℝ) (ha : 0 ≤ a)
    (excited : 0.013 < a^2) (hd : 0 ≤ d) (near : d^2 < 0.00000004)
    (tri : a ≤ b+d) : 0.113 < b := by
  have a1 : 0.1135 < a := by nlinarith
  have d1 : d < 0.0002 := by nlinarith
  linarith

#print axioms raw_bound
#print axioms separated
end PartnerReload
