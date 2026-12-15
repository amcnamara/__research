import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
A family of tag translations, acting on an affine coset. The sign
function can incorporate any chosen nonlinear tests on the inspected
rows. Each disjoint set of directions costs at most one copy of the
diagonal. No assumption of independent outputs of the test.
-/
namespace LocalPairCut

variable {T D : Type*} [Fintype T] [Fintype D] [AddGroup D]

def orbit (φ : D → Equiv.Perm T) (f : T → ℝ) (t : T) := ∑ d, f (φ d t)
def score (φ : D → Equiv.Perm T) (f : T → ℝ) (d : D) :=
  ∑ t, f t * f (φ d t)

theorem nonnegative (φ : D → Equiv.Perm T)
    (law : ∀ d s t, φ d (φ s t) = φ (d + s) t) (f : T → ℝ) :
    0 ≤ ∑ d, score φ f d := by
  have fixed (s : D) (t : T) : orbit φ f (φ s t) = orbit φ f t := by
    unfold orbit
    simp only [law]
    exact Equiv.sum_comp (Equiv.addRight s) (fun d => f (φ d t))
  have eq (s : D) : ∑ t, f (φ s t) * orbit φ f t = ∑ t, f t * orbit φ f t := by
    have h := Equiv.sum_comp (φ s) (fun t => f t * orbit φ f t)
    simpa only [fixed] using h
  have id : ∑ t, (orbit φ f t)^2 =
      (Fintype.card D : ℝ) * ∑ d, score φ f d := by
    calc
      _ = ∑ t, ∑ d, f (φ d t) * orbit φ f t := by
        simp only [← Finset.sum_mul, orbit, pow_two]
      _ = ∑ _s : D, ∑ t, f t * orbit φ f t := by rw [Finset.sum_comm]; simp only [eq]
      _ = _ := by
        simp only [score, orbit, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := D)) (t := Finset.univ (α := T))]
  have hp : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← id]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem charge [DecidableEq D] (φ : D → Equiv.Perm T)
    (law : ∀ d s t, φ d (φ s t) = φ (d + s) t) (zero : ∀ t, φ 0 t = t)
    (f : T → ℝ) (sign : ∀ t, f t * f t = 1) :
    - (Fintype.card T : ℝ) ≤ ∑ d ∈ Finset.univ.erase 0, score φ f d := by
  have h := nonnegative φ law f
  have initial : score φ f 0 = (Fintype.card T : ℝ) := by
    simp [score, zero, sign]
  have eq := Finset.add_sum_erase (Finset.univ : Finset D) (score φ f) (Finset.mem_univ 0)
  linarith

#print axioms nonnegative
#print axioms charge
end LocalPairCut
