import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One finite classical message is sent before the receiver learns which input
bit to recover. The seed is uniform, shared, and independent of the input
and query. The local encoding and decoding functions are unrestricted.
The finite count below gives a linear bit bound at success probability 2/3.
For the entropy formulation and its quantum extension see A. Nayak (1999),
https://arxiv.org/abs/quant-ph/9904093. -/
namespace PhysicalPnp.TourSwitchLaneNoisy

open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Number of coordinates at which the receiver's prediction agrees with the word. -/
def score (x y : Bits n) : ℕ := ∑ i, if y i=x i then 1 else 0

/-- For a fixed prediction, either possible sender bit contributes a factor
of two for a match and one for a mismatch. -/
theorem score_sum (y : Bits n) : (∑ x : Bits n, 2^score x y)=3^n := by
  let f (i : Fin n) (b : Bool) := (2:ℕ)^(if y i=b then 1 else 0 : ℕ)
  have row (i : Fin n) : (∑ b : Bool, f i b)=3 := by
    cases bit : y i <;> simp [f,Fintype.sum_bool,bit]
  calc
    _ = ∑ x : Bits n, ∏ i, f i (x i) := by simp only [f,score,Finset.prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp only [row,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem sender_score [Fintype Γ] (send : Bits n→Γ) (read : Γ→Bits n) :
    (∑ x : Bits n, 2^score x (read (send x))) ≤ Fintype.card Γ * 3^n := by
  calc
    _ ≤ ∑ x : Bits n, ∑ g : Γ, 2^score x (read g) := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.single_le_sum (f:=fun g => 2^score x (read g))
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ (send x))
    _ = ∑ g : Γ, ∑ x : Bits n, 2^score x (read g) := Finset.sum_comm
    _ = _ := by simp [score_sum]

private theorem succ_le_two_pow (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- The integer support line to the exponential at adjacent integer scores. -/
theorem tangent (a k : ℕ) : 2^a*(k+1) ≤ 2^k + a*2^a := by
  by_cases h : k<a
  · have bound := Nat.mul_le_mul_left (2^a) (show k+1≤a by omega)
    rw [Nat.mul_comm (2^a) a] at bound
    exact bound.trans (Nat.le_add_left _ _)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have bound := Nat.mul_le_mul_left (2^a) (succ_le_two_pow d)
    rw [pow_add]
    nlinarith

theorem moment_of_mean [Fintype S] (f : S→ℕ) (a : ℕ)
    (mean : Fintype.card S*a ≤ ∑ s, f s) :
    Fintype.card S*2^a ≤ ∑ s, 2^f s := by
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun (s:S) _ => tangent a (f s))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.mul_one] at summed
  have scaled := Nat.mul_le_mul_left (2^a) mean
  nlinarith

/-- The count of correct answers across all public seeds for this word and bit. -/
def correctSeeds [Fintype S] (send : S→Bits n→Γ) (read : S→Γ→Bits n)
    (x : Bits n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun s => read s (send s x) i=x i)).card

theorem sum_scores [Fintype S] (send : S→Bits n→Γ) (read : S→Γ→Bits n) (x : Bits n) :
    (∑ s, score x (read s (send s x)))=∑ i, correctSeeds send read x i := by
  simp only [score,correctSeeds]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole,Nat.cast_id]

private theorem mean_matches [Fintype S] (t : ℕ) (send : S→Bits (3*t)→Γ)
    (read : S→Γ→Bits (3*t)) (x : Bits (3*t))
    (correct : ∀ i, 2*Fintype.card S ≤ 3*correctSeeds send read x i) :
    Fintype.card S*(2*t) ≤ ∑ s, score x (read s (send s x)) := by
  have votes := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>correct i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum] at votes
  rw [sum_scores]
  nlinarith

/-- A common message alphabet must have at least (32/27)^t elements when
each of the 3t bits can be requested with success at least 2/3. -/
theorem alphabet_lower [Fintype S] [Nonempty S] [Fintype Γ] (t : ℕ)
    (send : S→Bits (3*t)→Γ) (read : S→Γ→Bits (3*t))
    (reliable : ∀ x i, 2*Fintype.card S ≤ 3*correctSeeds send read x i) :
    32^t ≤ Fintype.card Γ * 27^t := by
  have lower (x : Bits (3*t)) := moment_of_mean (fun s => score x (read s (send s x)))
    (2*t) (mean_matches t send read x (reliable x))
  have total : (∑ _x : Bits (3*t), Fintype.card S*2^(2*t)) ≤
      ∑ _s : S, Fintype.card Γ*3^(3*t) := calc
    _ ≤ ∑ x : Bits (3*t), ∑ s : S, 2^score x (read s (send s x)) :=
      Finset.sum_le_sum fun x _ => lower x
    _ = ∑ s : S, ∑ x : Bits (3*t), 2^score x (read s (send s x)) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun s _ => sender_score (send s) (read s)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi_const,
    Fintype.card_bool,pow_mul] at total
  change 8^t*(Fintype.card S*4^t) ≤ Fintype.card S*(Fintype.card Γ*27^t) at total
  rw [show 8^t*(Fintype.card S*4^t)=Fintype.card S*32^t by
    rw [mul_left_comm,←mul_pow]; rfl] at total
  exact Nat.le_of_mul_le_mul_left total Fintype.card_pos

/-- A classical message of h binary sites consequently requires at least
one site per 15 requested input bits. The previous exponential bound is sharper. -/
theorem bit_lower [Fintype S] [Nonempty S] (t h : ℕ)
    (send : S→Bits (3*t)→Bits h) (read : S→Bits h→Bits (3*t))
    (reliable : ∀ x i, 2*Fintype.card S ≤ 3*correctSeeds send read x i) : t≤5*h := by
  have count := alphabet_lower t send read reliable
  simp only [Fintype.card_pi_const,Fintype.card_bool] at count
  have bigger : 2^t*(27^t)^5 ≤ (2^(5*h))*(27^t)^5 := calc
    _ = (2*27^5)^t := by rw [mul_pow,pow_right_comm 27 5 t]
    _ ≤ (32^5)^t := Nat.pow_le_pow_left (by decide) t
    _ = (32^t)^5 := pow_right_comm 32 5 t
    _ ≤ (2^h*27^t)^5 := Nat.pow_le_pow_left count 5
    _ = _ := by rw [mul_pow,pow_mul,pow_right_comm 2 h 5]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_right bigger (Nat.pow_pos (Nat.pow_pos (by decide : 0<27))))

end PhysicalPnp.TourSwitchLaneNoisy
