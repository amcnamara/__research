import PhysicalPnp.ClauseWalshCharacters
import PhysicalPnp.ClauseOverlapLadderChain

/-! Communication discrepancy for Boolean inner product. The rectangle bound
allows the binary output to depend on the receiving party's entire word.
The inner-product communication lower bound is classical, see Chor and
Goldreich, *Unbiased Bits from Sources of Weak Randomness and Probabilistic
Communication Complexity* (1988), <https://doi.org/10.1137/0217015>. -/
namespace PhysicalPnp.FixedSearch.DotDialogue

open CubicEncoding (sign)
open scoped BigOperators

abbrev Sign (n : ℕ) := Fin n → Bool

def dot (a b : Sign n) : Bool := ClauseOverlapLadder.total (fun i => a i && b i)

def support (a : Sign n) : Finset (Fin n) := Finset.univ.filter (fun i => a i)

theorem support_injective : Function.Injective (support (n := n)) := by
  intro a b same
  funext i
  have agrees : (i ∈ support a) = (i ∈ support b) := congrArg (fun s => i ∈ s) same
  simpa [support] using agrees

private theorem total_product (x : Sign n) :
    sign (ClauseOverlapLadder.total x) = ∏ i, sign (x i) := by
  induction n with
  | zero => simp [ClauseOverlapLadder.total,sign]
  | succ n ih =>
    rw [Fin.prod_univ_succ,ClauseOverlapLadder.total,CubicEncoding.sign_xor,ih]
    rfl

theorem dot_character (a b : Sign n) : sign (dot a b) = ClauseWalsh.character (support a) b := by
  rw [dot,total_product,ClauseWalsh.character_product,support,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases h : a i <;> simp [h,sign]

theorem dot_parity (a b : Sign n) : dot a b = ClauseWalsh.parity (support a) b := by
  have same := dot_character a b
  cases h : dot a b <;> cases k : ClauseWalsh.parity (support a) b <;>
    simp [h,k,sign,ClauseWalsh.character] at *

theorem orthogonal (a c : Sign n) :
    (∑ b : Sign n, sign (dot a b) * sign (dot c b)) = if a=c then 2^n else 0 := by
  simp only [dot_character,ClauseWalsh.orthogonal,support_injective.eq_iff]

/-- Parseval for the indicator of an arbitrary set of left words. -/
theorem energy (A : Finset (Sign n)) :
    (∑ b : Sign n, (∑ a ∈ A, sign (dot a b))^2) = (2:ℤ)^n * A.card := by
  calc
    _ = ∑ b : Sign n, ∑ a ∈ A, ∑ c ∈ A, sign (dot a b) * sign (dot c b) := by
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    _ = ∑ a ∈ A, ∑ c ∈ A, ∑ b : Sign n, sign (dot a b) * sign (dot c b) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by simp [orthogonal,mul_comm]

private theorem sign_sq (b : Bool) : sign b^2 = 1 := by cases b <;> decide

/-- The squared correlation sum on one rectangle is bounded by its area
times the number of possible words on one side. -/
theorem rectangle_bound (A B : Finset (Sign n)) (reply : Sign n → Bool) :
    (∑ b ∈ B, sign (reply b) * ∑ a ∈ A, sign (dot a b))^2 ≤
      (2:ℤ)^n * (A.card * B.card) := by
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq B (fun b => sign (reply b))
    (fun b => ∑ a ∈ A, sign (dot a b))
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (f := fun b => (∑ a ∈ A, sign (dot a b))^2) (fun _ _ _ => sq_nonneg _)
  rw [energy] at sub
  simpa only [sign_sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Int.mul_one,
    mul_comm (B.card:ℤ),mul_assoc,one_mul] using cauchy.trans (mul_le_mul_of_nonneg_left sub
      (by positivity : 0 ≤ ∑ b ∈ B, sign (reply b)^2))

end PhysicalPnp.FixedSearch.DotDialogue
