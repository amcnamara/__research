import PhysicalPnp.OracleCantorWeights

/-! The exact weighted mean of the replies determines the whole binary
memory. Agreement on a bounded prefix makes the difference arbitrarily
small, with a cutoff exponential in the maximum address length. -/
namespace PhysicalPnp.OracleCantorCode

open OraclePhysical (Oracle)
noncomputable section

private def digit (u : ℕ → Bool) (i : ℕ) : ℝ := if u i then weight i else 0
private def value (u : ℕ → Bool) : ℝ := ∑' i, digit u i

private theorem between (u : ℕ → Bool) (i : ℕ) : 0 ≤ digit u i ∧ digit u i ≤ weight i := by
  cases h : u i <;> simp [digit,h,(weight_pos i).le]

private theorem sums (u : ℕ → Bool) : Summable (digit u) :=
  Summable.of_nonneg_of_le (fun i => (between u i).1) (fun i => (between u i).2) weights.summable

private theorem interval (u : ℕ → Bool) : 0 ≤ value u ∧ value u ≤ 1 :=
  ⟨tsum_nonneg (fun i => (between u i).1),((sums u).tsum_le_tsum (fun i => (between u i).2)
    weights.summable).trans_eq weights.tsum_eq⟩

private theorem shift (u : ℕ → Bool) : value u =
    (if u 0 then 2/3 else 0) + (1/3)*value (fun i => u (i+1)) := by
  rw [value,(sums u).tsum_eq_zero_add]
  congr 1
  · simp [digit,weight]
  · simp only [value,← tsum_mul_left]
    apply tsum_congr
    intro i
    cases h : u (i+1) <;> simp [digit,weight,h,pow_succ]
    ring

private theorem same_digit (u v : ℕ → Bool) (same : u 0 = v 0) :
    |value u-value v| = (1/3)*|value (fun i => u (i+1))-value (fun i => v (i+1))| := by
  rw [shift u,shift v,same,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/3)]

private theorem distinct_digit (u v : ℕ → Bool) (different : u 0 ≠ v 0) :
    1/3 ≤ |value u-value v| := by
  have a := interval (fun i => u (i+1))
  have b := interval (fun i => v (i+1))
  rw [shift u,shift v]
  cases hu : u 0 <;> cases hv : v 0 <;> simp_all only [Bool.false_eq_true,if_false,if_true,ne_eq,not_true_eq_false]
  · exact (by linarith : (1/3:ℝ) ≤ -((0+1/3*value (fun i => u (i+1)))-(2/3+1/3*value (fun i => v (i+1))))).trans (neg_le_abs _)
  · exact (by linarith : (1/3:ℝ) ≤ (2/3+1/3*value (fun i => u (i+1)))-(0+1/3*value (fun i => v (i+1)))).trans (le_abs_self _)

private theorem prefix_upper (k : ℕ) (u v : ℕ → Bool) (same : ∀ i<k,u i=v i) :
    |value u-value v| ≤ (1/3)^k := by
  induction k generalizing u v with
  | zero =>
    have a := interval u
    have b := interval v
    rw [pow_zero,abs_le]
    constructor <;> linarith
  | succ k ih =>
    rw [same_digit u v (same 0 (Nat.succ_pos _)),pow_succ']
    apply mul_le_mul_of_nonneg_left (ih _ _ (fun i h => same (i+1) (by omega))) (by norm_num)

private theorem prefix_lower (k : ℕ) (u v : ℕ → Bool) (same : ∀ i<k,u i=v i) (different : u k ≠ v k) :
    (1/3)^(k+1) ≤ |value u-value v| := by
  induction k generalizing u v with
  | zero => simpa using distinct_digit u v different
  | succ k ih =>
    rw [same_digit u v (same 0 (Nat.succ_pos _)),pow_succ']
    apply mul_le_mul_of_nonneg_left (ih _ _ (fun i h => same (i+1) (by omega)) different) (by norm_num)

theorem first_difference (a b : Oracle) (k : ℕ)
    (earlier : ∀ i<k,a (unrank i)=b (unrank i)) (different : a (unrank k) ≠ b (unrank k)) :
    (1/3)^(k+1) ≤ |signal a-signal b| ∧ |signal a-signal b| ≤ (1/3)^k :=
  ⟨prefix_lower k _ _ earlier different,prefix_upper k _ _ earlier⟩

/-- Read a digit by repeated comparisons with the middle of the Cantor gap.
This is executable on rationals and models exact comparisons on real inputs. -/
def decodeDigit {R : Type*} [LinearOrder R] [Field R] : ℕ → R → Bool
  | 0,y => decide (1/2 ≤ y)
  | k+1,y => decodeDigit k (3*y - (if 1/2 ≤ y then 2 else 0))

private theorem leading (u : ℕ → Bool) : decide ((1/2:ℝ) ≤ value u) = u 0 := by
  rw [shift u]
  have bounds := interval (fun i => u (i+1))
  cases h : u 0
  · simp only [Bool.false_eq_true,if_false,decide_eq_false_iff_not]
    linarith
  · simp only [if_true,decide_eq_true_eq]
    linarith

private theorem decoding (k : ℕ) (u : ℕ → Bool) : decodeDigit k (value u) = u k := by
  induction k generalizing u with
  | zero => exact leading u
  | succ k ih =>
    rw [decodeDigit]
    have rest : 3*value u - (if (1/2:ℝ) ≤ value u then 2 else 0) = value (fun i => u (i+1)) := by
      have first := leading u
      have eq := shift u
      cases h : u 0 <;> simp only [h,Bool.false_eq_true,if_false,if_true,
        decide_eq_false_iff_not,decide_eq_true_eq] at first eq
      · rw [if_neg first]; linarith
      · rw [if_pos first]; linarith
    rw [rest,ih]

theorem decode_address (a : Oracle) (w : Word) : decodeDigit (rank w) (signal a) = a w := by
  simpa only [unrank_rank] using decoding (rank w) (fun i => a (unrank i))

theorem signal_injective : Function.Injective signal := by
  intro a b equal
  by_contra distinct
  have existsIndex : ∃ i, a (unrank i) ≠ b (unrank i) := by
    by_contra! all
    exact distinct (funext fun w => by simpa only [unrank_rank] using all (rank w))
  let k := Nat.find existsIndex
  have earlier : ∀ i<k,a (unrank i)=b (unrank i) := fun i h => not_ne_iff.mp (Nat.find_min existsIndex h)
  have bound := (first_difference a b k earlier (Nat.find_spec existsIndex)).1
  rw [equal,sub_self,abs_zero] at bound
  exact (not_le_of_gt (by positivity : (0:ℝ)<(1/3)^(k+1))) bound

theorem common_lengths (a b : Oracle) (B : ℕ) (same : ∀w : Word,w.length≤B → a w=b w) :
    |signal a-signal b| ≤ (1/3)^(2^(B+1)-1 : ℕ) := by
  apply prefix_upper
  intro i inside
  apply same
  by_contra! long
  have lower := first_at_length (unrank i)
  rw [rank_unrank] at lower
  have growth : 2^(B+1) ≤ 2^(unrank i).length := Nat.pow_le_pow_right (by decide) long
  omega

end
end PhysicalPnp.OracleCantorCode
