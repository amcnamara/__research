import Mathlib.Tactic

/-! All signs are changes to the clauses. The inactive assignments and
each family of test columns are independent of these changes. -/
namespace AveragingTheActiveEdgeSigns

theorem literal (a y b exceptional : Bool) :
    (if exceptional then (if b then !y else (a ^^ y))
     else (if b then !(a ^^ y) else y)) =
    ((y ^^ (!a && b)) ^^ (a && exceptional)) := by
  cases a <;> cases y <;> cases b <;> cases exceptional <;> rfl

open Finset
variable {I B H : Type} [Fintype I] [Fintype B] [Fintype H] [DecidableEq I]

theorem diagonal (sgn : B → I → ℝ)
    (orth : ∀ i j, ∑ b, sgn b i * sgn b j =
      if i = j then (Fintype.card B : ℝ) else 0)
    (v : I → H → ℝ) :
    ∑ b, ∑ a, (∑ i, sgn b i * v i a)^2 =
      Fintype.card B * ∑ i, ∑ a, (v i a)^2 := by
  have each (a : H) : ∑ b, (∑ i, sgn b i * v i a)^2 =
      Fintype.card B * ∑ i, (v i a)^2 := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    simp_rw [show ∀ j b, sgn b i * v i a * (sgn b j * v j a) =
      (sgn b i * sgn b j) * (v i a * v j a) by intros; ring, ← sum_mul, orth]
    simp
  rw [sum_comm]
  simp_rw [each]
  rw [← mul_sum, sum_comm]

variable {P K : Type} [Fintype P] [Fintype K]

open scoped Classical
omit [Fintype B] [Fintype H] [DecidableEq I] in
theorem imageCount (whereAt : P → I → K)
    (inj : ∀ p, Function.Injective (whereAt p)) (mass : K → ℝ)
    (pos : ∀ x, 0 ≤ mass x) (cost : ℝ)
    (rare : ∀ x, ((univ.filter (fun p => x ∈ Set.range (whereAt p))).card : ℝ) ≤ cost) :
    ∑ p, ∑ i, mass (whereAt p i) ≤ cost * ∑ x, mass x := by
  classical
  have each (p : P) : ∑ i, mass (whereAt p i) =
      ∑ x, if x ∈ Set.range (whereAt p) then mass x else 0 := by
    rw [← sum_filter]
    have eq : univ.filter (fun x => x ∈ Set.range (whereAt p)) =
        univ.image (whereAt p) := by ext; simp
    rw [eq, sum_image (inj p).injOn]
  simp_rw [each]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (rare x) (pos x)

#print axioms literal
#print axioms diagonal
#print axioms imageCount
end AveragingTheActiveEdgeSigns
