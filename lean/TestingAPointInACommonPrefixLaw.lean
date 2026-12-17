import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
At opposite proposals one tests two characters. They agree up to a sign at
one proposal and the opposite sign at the other. Bound the coefficient of
any point table that can be removed without losing positive semidefiniteness.
-/

namespace TestingAPointInACommonPrefixLaw

theorem opposite {a b ε : ℝ}
    (plain : |a-b| ≤ 2*ε) (withTerminals : |a+b| ≤ 2*ε) :
    |a| ≤ 2*ε ∧ |b| ≤ 2*ε := by
  obtain ⟨u,v⟩ := abs_le.mp plain
  obtain ⟨w,r⟩ := abs_le.mp withTerminals
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

variable {I : Type} [Fintype I]

theorem point (G : I → I → ℝ) (x : I → ℝ)
    (sign : ∀ i, x i * x i = 1) (m δ : ℝ)
    (diag : ∀ i, G i i = 1) (off : ∀ i j, i ≠ j → |G i j| ≤ δ)
    (rest : ∀ c : I → ℝ, 0 ≤ ∑ i, ∑ j, c i * (G i j - m * x i * x j) * c j) :
    m * (Fintype.card I : ℝ)^2 ≤ Fintype.card I * (1 + (Fintype.card I - 1)*δ) := by
  classical
  have unit (i : I) : |x i| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1),sq_abs,sq,sq,sign,one_mul]
  have entry (i j : I) :
      x i * (G i j - m*x i*x j) * x j ≤ (if i=j then 1-δ else 0) + (δ-m) := by
    have e : x i * (G i j - m*x i*x j) * x j = x i * G i j * x j - m := by
      rw [show x i * (G i j - m*x i*x j) * x j =
        x i * G i j * x j - m * (x i * x i) * (x j * x j) by ring,sign,sign,mul_one,mul_one]
    rw [e]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,diag,mul_one,sign]
      linarith
    rw [if_neg h]
    have u := le_abs_self (x i * G i j * x j)
    rw [abs_mul,abs_mul,unit,unit,mul_one,one_mul] at u
    linarith [off i j h]
  have h : (0:ℝ) ≤ ∑ i : I, ∑ j : I, ((if i=j then 1-δ else 0) + (δ-m)) :=
    le_trans (rest x) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry i j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

#print axioms opposite
#print axioms point
end TestingAPointInACommonPrefixLaw
