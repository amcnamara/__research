import Mathlib

/-! A table chosen after seeing all the edges. The certificate accounts
for the shared linear response and one optimizing vertex per proposal. -/
namespace OneLabelForEachSharedIntervention
open Real Finset

theorem edgeCapacity (n k : ℝ) :
    2*k*(n-k) ≤ n^2/2 := by
  nlinarith [sq_nonneg (n - 2*k)]

theorem cells {t : ℕ} (u z y : BitVec t) :
    (z ^^^ u = y ^^^ u) ↔ z = y := by
  constructor
  · intro h
    have v := congrArg (fun a : BitVec t => a ^^^ u) h
    simpa [BitVec.xor_assoc] using v
  · rintro rfl
    rfl

variable {Ω I : Type} [Fintype Ω] [Fintype I]

/-- N is the number of independent cells in all tables, and A is a
descriptor-and-vertices score averaged across cells, minus one half.
Only the fixed-choice exponential moment is assumed. -/
theorem adaptive (w : Ω → ℝ) (A : I → Ω → ℝ) (pick : Ω → I)
    (L N d : ℝ) (hw : ∀ o, 0 ≤ w o) (hn : ∑ o, w o = 1)
    (size : (Fintype.card I : ℝ) ≤ exp L)
    (mgf : ∀ i, ∑ o, w o * exp (4*N*d*A i o) ≤ exp (2*N*d^2))
    (mean : ∑ o, w o * A (pick o) o = d) :
    2*N*d^2 ≤ L := by
  let t := 4*N*d^2
  have lower : exp t ≤ ∑ o, w o * exp (4*N*d*A (pick o) o) := by
    calc
      _ = ∑ o, ((w o * A (pick o) o) * (4*N*d) + w o * (1-t)) * exp t := by
        rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, mean, hn]
        dsimp [t]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun o _ => ?_
        have h := mul_le_mul_of_nonneg_left
            (add_one_le_exp (4*N*d*A (pick o) o - t)) (mul_nonneg (hw o) (exp_pos t).le)
        rw [mul_assoc (w o) (exp t) (exp _), ← exp_add,
            show t + (4*N*d*A (pick o) o - t) = 4*N*d*A (pick o) o by ring] at h
        exact le_trans (le_of_eq (by ring)) h
  have top : exp t ≤ exp (L + 2*N*d^2) := by
    calc
      _ ≤ _ := lower
      _ ≤ ∑ o, ∑ i, w o * exp (4*N*d*A i o) := by
        refine sum_le_sum fun o _ => ?_
        exact single_le_sum (f := fun i => w o * exp (4*N*d*A i o))
          (fun i _ => mul_nonneg (hw o) (exp_pos _).le) (mem_univ (pick o))
      _ ≤ ∑ _i : I, exp (2*N*d^2) := by
        rw [sum_comm]
        exact sum_le_sum fun i _ => mgf i
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, exp_add]
        exact mul_le_mul_of_nonneg_right size (exp_pos _).le
  have ht := exp_le_exp.mp top
  dsimp [t] at ht
  linarith

#print axioms edgeCapacity
#print axioms cells
#print axioms adaptive
end OneLabelForEachSharedIntervention
