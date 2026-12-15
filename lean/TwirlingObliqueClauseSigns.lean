import OverlappingViolationSubspaces

/-! Two uses of the same short family of signs.  For the first, take the
target to be constant one. For the second, take the target character of
a free unit. No independence of different matrix entries is assumed. -/
namespace TwirlingObliqueClauseSigns
open Finset

variable {I J : Type*}

theorem average (L : Finset I) (S : Finset J)
    (w t : I → ℝ) (sign : I → J → ℝ) (G M : J → J → ℝ)
    (b δ : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (bias : ∀ i ∈ S, ∀ j ∈ S,
      |(∑ p ∈ L, w p * t p * sign p i * sign p j) - M i j| ≤ δ)
    (row : ∀ i ∈ S, ∑ j ∈ S, |G i j| ≤ b)
    (col : ∀ j ∈ S, ∑ i ∈ S, |G i j| ≤ b) (x : J → ℝ) :
    ∑ i ∈ S, (∑ j ∈ S, ((∑ p ∈ L,
      w p * t p * sign p i * G i j * sign p j) - G i j * M i j) * x j)^2
      ≤ (δ * b)^2 * ∑ j ∈ S, (x j)^2 := by
  apply OverlappingViolationSubspaces.discarded S S _ (fun i j => δ * |G i j|) x
    (δ*b) (mul_nonneg hd hb)
  · intro i hi j hj
    have h : (∑ p ∈ L, w p * t p * sign p i * G i j * sign p j) - G i j * M i j =
        ((∑ p ∈ L, w p * t p * sign p i * sign p j) - M i j) * G i j := by
      rw [sub_mul, sum_mul, mul_comm (M i j)]
      exact congrArg (· - G i j * M i j) (sum_congr rfl fun _ _ => by ring)
    rw [h, abs_mul]
    exact mul_le_mul_of_nonneg_right (bias i hi j hj) (abs_nonneg _)
  · intro i hi
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i hi) hd
  · intro j hj
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (col j hj) hd

/-- Same random translation on every gate.  The one-step hypothesis controls
the two endpoints on the ideal incoming vector and is averaged before the
square root. No conditioning on earlier steps being present. -/
theorem translated (L : Finset I) (w : I → ℝ) (hw : ∀ i ∈ L, 0 ≤ w i)
    (T : ℕ) (err loss : I → ℕ → ℝ) (η : ℝ)
    (start : ∀ i ∈ L, err i 0 = 0)
    (nonneg : ∀ i ∈ L, ∀ k, 0 ≤ err i k)
    (step : ∀ i ∈ L, ∀ k < T, err i (k+1) ≤ err i k + loss i k)
    (avg : ∀ k < T, ∑ i ∈ L, w i * loss i k ^ 2 ≤ 8 * η) :
    ∑ i ∈ L, w i * err i T ^ 2 ≤ 8 * T ^ 2 * η := by
  have path (i : I) (hi : i ∈ L) (n : ℕ) (hn : n ≤ T) :
      err i n ≤ ∑ k ∈ range n, loss i k := by
    induction n with
    | zero => simp [start i hi]
    | succ k ih =>
      rw [sum_range_succ]
      exact (step i hi k hn).trans (add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl)
  have point (i : I) (hi : i ∈ L) :
      err i T ^ 2 ≤ T * ∑ k ∈ range T, loss i k ^ 2 := by
    refine (pow_le_pow_left₀ (nonneg i hi T) (path i hi T le_rfl) 2).trans ?_
    simpa only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one, card_range] using
      sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℝ)) (loss i)
  calc
    _ ≤ ∑ i ∈ L, w i * (T * ∑ k ∈ range T, loss i k ^ 2) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (point i hi) (hw i hi)
    _ = (T : ℝ) * ∑ k ∈ range T, ∑ i ∈ L, w i * loss i k ^ 2 := by
      rw [sum_comm (s := range T)]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun _ _ => by ring
    _ ≤ (T : ℝ) * ∑ _k ∈ range T, 8 * η :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => avg k (mem_range.mp hk))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      ring
end TwirlingObliqueClauseSigns

#print axioms TwirlingObliqueClauseSigns.average
#print axioms TwirlingObliqueClauseSigns.translated
