import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneChargePerQuadraticCell

variable {U : Type*} [Fintype U]

/-- Translation by u is a permutation. As u runs, every partner of
    each point occurs once. Use unnormalised rational Walsh sums. -/
structure Moves (U : Type*) where
  tr : U → U ≃ U
  step : U → U ≃ U
  equal : ∀ x u, tr u x = step x u

def AC (m : Moves U) (f : U → ℚ) (u : U) : ℚ :=
  ∑ x, f x * f (m.tr u x)

lemma sumAC (m : Moves U) (f : U → ℚ) :
    (∑ x, f x)^2 = ∑ u, AC m f u := by
  unfold AC
  rw [sq, Finset.sum_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [m.equal x, ← Finset.mul_sum]
  rw [(m.step x).sum_comp f]

lemma unit (σ : U ≃ U) (f : U → ℚ) (c : ℚ) (hv : (∑ x, f x) ≠ 0)
    (he : ∀ x, f (σ x) = c * f x) : c = 1 := by
  apply mul_right_cancel₀ hv
  rw [one_mul, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun x _ => (he x).symm).trans (σ.sum_comp f)

/-- For a fixed outside translation, the four signs obtained by
    fixing the two visible variables have balanced derivatives, or
    constant derivatives whose signs multiply to one. -/
def Parallel (m : Moves U) (f : Bool → Bool → U → ℚ) : Prop :=
  ∀ u, (∀ i j, AC m (f i j) u = 0) ∨
    ∃ c : Bool → Bool → ℚ, c false false = c false true * c true false * c true true ∧
      ∀ i j x, f i j (m.tr u x) = c i j * f i j x

lemma fourth (m : Moves U) (f : Bool → Bool → U → ℚ) (hp : Parallel m f)
    (hh : ∀ i j x, (f i j x)^2 = 1)
    (hb : (∑ x, f false true x) ≠ 0)
    (hc : (∑ x, f true false x) ≠ 0)
    (hd : (∑ x, f true true x) ≠ 0) :
    (∑ x, f false false x)^2 = (∑ x, f true true x)^2 := by
  rw [sumAC m, sumAC m]
  apply Finset.sum_congr rfl
  intro u _
  rcases hp u with h | ⟨c,h,p⟩
  · rw [h,h]
  have hc1 := unit _ _ _ hb (p false true)
  have hc2 := unit _ _ _ hc (p true false)
  have hc3 := unit _ _ _ hd (p true true)
  rw [hc1,hc2,hc3,one_mul,one_mul] at h
  unfold AC
  apply Finset.sum_congr rfl
  intro x _
  rw [p,p,h,hc3,one_mul,one_mul,← sq,← sq,hh,hh]

lemma square (a b c d : ℚ) (h : b ≠ 0 → c ≠ 0 → d ≠ 0 → a^2 = d^2) :
    2 * |d| * (|b| + |c|) ≤ a^2 + b^2 + c^2 + d^2 := by
  have eb := sq_nonneg (|b| - |d|)
  have ec := sq_nonneg (|c| - |d|)
  by_cases hb : b = 0
  · rw [hb,abs_zero]
    nlinarith only [ec,sq_abs c,sq_abs d,sq_nonneg a]
  by_cases hc : c = 0
  · rw [hc,abs_zero]
    nlinarith only [eb,sq_abs b,sq_abs d,sq_nonneg a]
  by_cases hd : d = 0
  · rw [hd,abs_zero]
    nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  nlinarith only [eb,ec,sq_abs b,sq_abs c,sq_abs d,h hb hc hd]

theorem oneCell (m : Moves U) (f : Bool → Bool → U → ℚ) (hp : Parallel m f)
    (hh : ∀ i j x, (f i j x)^2 = 1) :
    2 * |∑ x, f true true x| * (|∑ x, f false true x| + |∑ x, f true false x|) ≤
      (∑ x, f false false x)^2 + (∑ x, f false true x)^2 +
        (∑ x, f true false x)^2 + (∑ x, f true true x)^2 :=
  square _ _ _ _ (fourth m f hp hh)

theorem threeOnly :
    (0:ℚ)^2 + 1^2 + 1^2 + 1^2 < 2 * |(1:ℚ)| * (|1| + |1|) := by
  rw [abs_one]
  norm_num

#print axioms OneChargePerQuadraticCell.oneCell
#print axioms OneChargePerQuadraticCell.threeOnly

end OneChargePerQuadraticCell
