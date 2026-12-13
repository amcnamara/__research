import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace PublicPairContraction

variable {V ι : Type} [AddCommMonoid V]

/-- A binary form is a sum of the used coordinate forms. -/
theorem diagonal (B : V → V → ZMod 2) (w : V) (e : ι → V)
    (symm : ∀ x y, B x y = B y x)
    (zero : ∀ y, B 0 y = 0)
    (add : ∀ x y z, B (x+y) z = B x z + B y z)
    (elem : ∀ i, B (e i) (e i) = B (e i) w)
    (s : Finset ι) : B (∑ i ∈ s, e i) (∑ i ∈ s, e i) = B (∑ i ∈ s, e i) w := by
  classical
  have twice : ∀ a : ZMod 2, a+a=0 := by decide
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni, add, symm (e i), add, symm (∑ j ∈ s, e j) (e i),
      symm (∑ j ∈ s, e j) (e i + ∑ j ∈ s, e j), add, ih, elem, add]
    rw [add_assoc, ← add_assoc (B (e i) (∑ j ∈ s, e j)), twice, zero_add]

theorem recovered_answer (T : V → V → V → ZMod 2) (a : V → ZMod 2)
    (w : V) (e : ι → V) (s : Finset ι)
    (swap : ∀ x y z, T x y z = T y x z)
    (symm : ∀ x y, T w x y = T w y x)
    (zero : ∀ y, T w 0 y = 0)
    (add : ∀ x y z, T w (x+y) z = T w x z + T w y z)
    (elem : ∀ i, T w (e i) (e i) = T w (e i) w)
    (rank_one : ∀ x y, T (∑ i ∈ s, e i) x y = a x * a y)
    (normalized : a w = 1) :
    a (∑ i ∈ s, e i) = 1 := by
  have h := diagonal (T w) w e symm zero add elem s
  rw [swap w, swap w, rank_one, rank_one, normalized, one_mul, one_mul] at h
  exact h

theorem cutoff (p : ℚ)
    (bound : (63/64:ℚ)*649*p ≤ 3201/12800*(1+2*649*p)) :
    p < 1/1250 ∧ p < (52/100)*(3/2)^19*(63/128)^20 := by
  constructor <;> linarith

def profile : ℕ → ℚ
  | 0 => (1/2:ℚ)^20
  | r+1 => 2*(1-(2:ℚ)^r/2^20) * profile r

theorem separation :
    (63/64:ℚ)^20 * profile 11 < 2/1250 ∧
    2/1250 < (63/64:ℚ)^20 * profile 12 := by
  norm_num [profile]

#print axioms diagonal
#print axioms recovered_answer
#print axioms cutoff
#print axioms separation

end PublicPairContraction
