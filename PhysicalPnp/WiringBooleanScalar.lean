import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic

/-! A scalar polynomial over the field with five elements detects the all-zero
binary word only if its total degree is at least one quarter of the number of
independently variable flags. The proof uses the unary Chevalley–Warning theorem. -/

namespace PhysicalPnp.WiringBooleanScalar

open MvPolynomial

local instance prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Field5 := ZMod 5
abbrev Polynomial (I : Type*) := MvPolynomial I Field5

def bit (b : Bool) : Field5 := if b then 1 else 0

/-- Calibration on all Boolean words, with no condition off the Boolean cube. -/
def Isolates (f : Polynomial I) : Prop :=
  ∀ s : I → Bool, eval (fun i => bit (s i)) f = 0 ↔ ∀ i, s i = false

private theorem degree_expand (f : Polynomial I) (k : ℕ) :
    (expand k f).totalDegree ≤ k * f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [expand_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    ∑ i ∈ m.support, (((X i : Polynomial I) ^ k) ^ m i).totalDegree
        = k * m.sum (fun _ e => e) := by
      rw [Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [←pow_mul]; exact totalDegree_X_pow i _)
    _ ≤ k * f.totalDegree := Nat.mul_le_mul_left k (le_totalDegree hm)

private theorem eval_expand (f : Polynomial I) (y : I → Field5) (k : ℕ) :
    eval y (expand k f) = eval (fun i => y i ^ k) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [expand_C, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, expand_X, map_pow, eval_X, hp]

private theorem fourth : ∀ a : Field5, a ^ 4 = bit (decide (a ≠ 0)) := by decide

/-- A polynomial with a single Boolean zero at the origin. Substituting the
fourth powers of field elements turns its Boolean zero into a single field zero. -/
theorem degree_lower [Fintype I] (f : Polynomial I) (calibrated : Isolates f) :
    Fintype.card I ≤ 4 * f.totalDegree := by
  classical
  have zero_iff (y : I → Field5) : eval y (expand 4 f) = 0 ↔ y = 0 := by
    rw [eval_expand, show (fun i => y i ^ 4) = (fun i => bit (decide (y i ≠ 0))) from
      funext (fun i => fourth (y i)), calibrated]
    simp only [decide_eq_false_iff_not, not_not, funext_iff, Pi.zero_apply]
  by_contra! small
  have divides := char_dvd_card_solutions (K:=Field5) (f:=expand 4 f) 5 (lt_of_le_of_lt (degree_expand f 4) small)
  have single := Fintype.card_of_subtype ({0} : Finset (I → Field5))
    (fun y => by simpa only [Finset.mem_singleton] using (zero_iff y).symm)
  rw [single, Finset.card_singleton] at divides
  norm_num at divides

end PhysicalPnp.WiringBooleanScalar
