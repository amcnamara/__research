import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ColdWalkLeaf

/-- On the discriminant 1/2 pair, three steps implement the minus sign. -/
theorem cube {E : Type*} [AddCommGroup E] (W : E →+ E) (u v : E)
    (a : W u = v) (b : W v = v-u) : W (W (W u)) = -u := by
  rw [a,b, map_sub,b,a,sub_right_comm,sub_self,zero_sub]

/-- A failed measurement leaves the ray perpendicular to the desired state.
    Measure the old ray, then retry. -/
theorem repeat_failure (q : ℝ) :
    (1-q)*(1-q) + q*q = 1-2*q*(1-q) := by ring

theorem pos_sum (l : List ℝ) (h : ∀ q ∈ l, 0 ≤ q) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih (fun q hq => h q (by simp [hq])))

/-- Unnormalized zero-change and one-change masses along the actual path. -/
def mass : List ℝ → ℝ × ℝ
  | [] => (1,0)
  | a :: rest =>
    let m := mass rest
    ((1-a)*m.1, (1-a)*m.2 + a*m.1)

theorem first_branch (l : List ℝ) (valid : ∀ q ∈ l, 0 ≤ q ∧ q ≤ 1)
    (small : l.sum ≤ 1) :
    1-l.sum ≤ (mass l).1 ∧ (1-l.sum)*l.sum ≤ (mass l).2 := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    rw [List.sum_cons] at small ⊢
    obtain ⟨ha,hb⟩ := valid a (by simp)
    have pos : 0 ≤ l.sum := pos_sum l (fun i hi => (valid i (by simp [hi])).1)
    obtain ⟨h0,h1⟩ := ih (fun q h => valid q (by simp [h])) (by linarith)
    simp only [mass]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hb)]
    · have f := mul_le_mul_of_nonneg_left h0 ha
      have g := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb)
      nlinarith [mul_nonneg ha (sq_nonneg l.sum), sq_nonneg a]

#print axioms cube
#print axioms repeat_failure
#print axioms first_branch
end ColdWalkLeaf
