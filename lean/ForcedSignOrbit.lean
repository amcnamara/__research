import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Finset

/-! An operator-norm test on an arbitrary supplied input state.
    Only the actual offset translations enter the derivatives. -/
namespace ForcedSignOrbit

variable {G A : Type*} [Fintype G] [AddCommGroup G]
    [NormedRing A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A] [StarModule ℝ A]

private def mass (f : G → ℝ) := (Fintype.card G : ℝ)⁻¹ * ∑ b, f b

private theorem mono {f g : G → ℝ} (h : ∀ i, f i ≤ g i) : mass f ≤ mass g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

private theorem square (f : G → ℝ) :
    (mass f)^2 ≤ mass (fun i => (f i)^2) := by
  have p : (0:ℝ) < Fintype.card G := by positivity
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  unfold mass
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (Fintype.card G : ℝ)⁻¹ ^ 2)).trans ?_
  rw [← mul_assoc, sq, mul_assoc (_:ℝ) _ (Fintype.card G:ℝ),
    inv_mul_cancel₀ p.ne', mul_one]

private theorem dyadic (f : G → ℝ) (n : ℕ) :
    (mass f)^(2^n) ≤ mass (fun i => (f i)^(2^n)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (square f) _).trans ?_
    simpa only [pow_succ' 2 n, pow_mul] using ih (fun i => (f i)^2)

def translate (F : G → A) (h b : G) := F (b+h) * star (F b)
def diff (f : G → ℝ) (h b : G) := f (b+h) * f b

def test (f : G → ℝ) (F : G → A) : A :=
  (Fintype.card G : ℝ)⁻¹ • ∑ b, f b • F b

def hasDegree : ℕ → (G → A) → Prop
  | 0, F => ∃ a : A, ‖a‖ ≤ 1 ∧ ∀ b, F b = a
  | n+1, F => ∀ h, hasDegree n (translate F h)

def moment : ℕ → (G → ℝ) → ℝ
  | 0, f => (mass f)^2
  | n+1, f => mass fun h => moment n (diff f h)

omit [CStarRing A] in
private theorem identity (f : G → ℝ) (F : G → A) :
    test f F * star (test f F) =
    (Fintype.card G : ℝ)⁻¹ • ∑ h, test (diff f h) (translate F h) := by
  unfold test
  rw [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,star_sum,
      Finset.mul_sum, ← Finset.smul_sum]
  congr 1
  congr 1
  rw [sum_comm (f := fun h b => diff f h b • translate F h b)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun h => ?_
  simp only [diff, translate, Equiv.coe_addLeft, star_smul, star_trivial,
    smul_mul_assoc, mul_smul_comm, mul_smul]
  exact smul_comm _ _ _

private theorem step (f : G → ℝ) (F : G → A) :
    ‖test f F‖^2 ≤ mass fun h => ‖test (diff f h) (translate F h)‖ := by
  rw [sq, ← CStarRing.norm_self_mul_star, identity, norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- The exponent and the cube dimension are both indexed starting at one.
    There is no normalized trace or dimension factor. -/
theorem bound (n : ℕ) (f : G → ℝ) (F : G → A) (h : hasDegree n F) :
    ‖test f F‖^(2^(n+1)) ≤ moment n f := by
  induction n generalizing f F with
  | zero =>
    obtain ⟨a,ha,hF⟩ := h
    have ht : test f F = (mass f) • a := by
      simp only [test,hF, ← sum_smul, smul_smul,mass]
    rw [ht,norm_smul]
    change (‖mass f‖ * ‖a‖)^2 ≤ (mass f)^2
    rw [Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg a])
  | succ n ih =>
    rw [pow_succ' 2 (n+1), pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (step f F) _).trans ?_
    refine (dyadic (fun t => ‖test (diff f t) (translate F t)‖) (n+1)).trans ?_
    exact mono fun t => ih _ _ (h t)

#print axioms bound
end ForcedSignOrbit
