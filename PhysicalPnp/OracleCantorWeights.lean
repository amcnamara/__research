import PhysicalPnp.OraclePhysical
import Mathlib.Analysis.SpecificLimits.Basic

/-! A binary-word enumeration and a normalized probability distribution.
The empty word has index zero, and every length precedes the next. -/
namespace PhysicalPnp.OracleCantorCode

def rank : Word → ℕ
  | [] => 0
  | b::w => 2 * rank w + (if b then 2 else 1)

def unrank : ℕ → Word
  | 0 => []
  | k+1 => decide (k%2=1) :: unrank (k/2)
termination_by n => n

theorem unrank_rank (w : Word) : unrank (rank w) = w := by
  induction w with
  | nil => simp [rank,unrank]
  | cons b w ih =>
    cases b <;> simp only [rank,Bool.false_eq_true,if_false,if_true]
    · rw [unrank]
      simp [ih]
    · rw [show 2*rank w+2=(2*rank w+1)+1 by omega,unrank]
      simp [ih,show (2*rank w+1)/2=rank w by omega]

theorem rank_unrank (n : ℕ) : rank (unrank n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [unrank,rank]
    | succ k =>
      rw [unrank,rank,ih (k/2) (by omega)]
      split <;> simp_all <;> omega

def index : Word ≃ ℕ := ⟨rank,unrank,unrank_rank,rank_unrank⟩

@[simp] theorem index_apply (w : Word) : index w = rank w := rfl

theorem length_le (w : Word) : w.length ≤ rank w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [rank] <;> omega

theorem first_at_length (w : Word) : 2^w.length ≤ rank w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.length_cons,pow_succ,rank,Bool.false_eq_true,if_false,if_true] <;> omega

noncomputable def weight (n : ℕ) : ℝ := (2/3)*(1/3)^n

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weights : HasSum weight 1 := by
  convert (hasSum_geometric_of_lt_one (r:=(1/3:ℝ)) (by norm_num) (by norm_num)).mul_left (2/3:ℝ) using 1
  norm_num

/-- This bound is uniform over every finite subset of addresses. -/
theorem mean_bound (s : Finset Word) : (∑ w∈s,(w.length:ℝ)*weight (rank w)) ≤ 2 := by
  let envelope : ℕ → ℝ := fun n => (2/3)*(2/3)^n
  have total : HasSum envelope 2 := by
    convert (hasSum_geometric_of_lt_one (r:=(2/3:ℝ)) (by norm_num) (by norm_num)).mul_left (2/3:ℝ) using 1
    norm_num
  calc
    _ ≤ ∑ w∈s,envelope (index w) := by
      refine Finset.sum_le_sum (fun w _ => ?_)
      have grows : ∀ n : ℕ, n ≤ 2^n := by
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [pow_succ]; have := Nat.two_pow_pos n; omega
      have upper : (w.length:ℝ) ≤ 2^(rank w) := by exact_mod_cast (length_le w).trans (grows _)
      have mulbound := mul_le_mul_of_nonneg_right upper (weight_pos (rank w)).le
      apply mulbound.trans_eq
      simp only [index_apply,envelope,weight]
      rw [show (2/3:ℝ) = 2*(1/3) by norm_num,mul_pow]
      ring
    _ = ∑ i∈s.map index.toEmbedding,envelope i := by simp [Finset.sum_map]
    _ ≤ 2 := (total.summable.sum_le_tsum _ (fun _ _ => by dsimp [envelope]; positivity)).trans_eq total.tsum_eq

noncomputable def signal (a : OraclePhysical.Oracle) : ℝ :=
  ∑' i : ℕ, if a (index.symm i) then weight i else 0

end PhysicalPnp.OracleCantorCode
