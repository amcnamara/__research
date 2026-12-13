import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Finite probability bounds after counting surviving differences of
   one selected public SAT word. N is the size of a false flip space
   and H the number of possible hash outputs. -/
namespace PublicBucketDeficiency

theorem kernel (N H p : ℚ) (H0 : 0 < H)
    (mean : (1 + p) * (N / H) ≤ 1 + (N - 1) / H) :
    p * N ≤ H - 1 := by
  have h := mul_le_mul_of_nonneg_right mean H0.le
  rw [mul_assoc, div_mul_cancel₀ _ H0.ne', add_mul 1 _ H, div_mul_cancel₀ _ H0.ne'] at h
  linarith

theorem deficient_event (N H p s : ℚ) (N0 : 0 < N) (H0 : 0 < H)
    (mean : (1 + p) * (N / H) ≤ 1 + (N - 1) / H)
    (retained : s ≤ p / H) :
    s * N ≤ 1 - 1 / H := by
  have k := kernel N H p H0 mean
  have h := mul_le_mul_of_nonneg_right retained N0.le
  rw [div_mul_eq_mul_div] at h
  calc s * N ≤ p * N / H := h
       _ ≤ (H - 1) / H := div_le_div_of_nonneg_right k H0.le
       _ = 1 - 1 / H := by rw [sub_div, div_self H0.ne']

theorem correlated (N H C s : ℚ) (s0 : 0 ≤ s)
    (deficient : s * N ≤ H - 1) (hit : s * H ≤ C) :
    s * (s * N) ≤ C := by
  calc s * (s * N) ≤ s * (H - 1) := mul_le_mul_of_nonneg_left deficient s0
       _ ≤ s * H := mul_le_mul_of_nonneg_left (by linarith) s0
       _ ≤ C := hit

#print axioms kernel
#print axioms deficient_event
#print axioms correlated

end PublicBucketDeficiency
