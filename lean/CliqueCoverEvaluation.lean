import Std.Tactic

/-! A polynomial certificate of an omitted-vertex cover for each literal edge. -/
namespace CliqueCoverEvaluation

def value (x : Int) : List Int → Int
  | [] => 1
  | c :: cs => (x-c) * value x cs

theorem value_zero (x : Int) (cs : List Int) : value x cs = 0 ↔ x ∈ cs := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    simp only [value, Int.mul_eq_zero, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by omega)
      · exact Or.inr h

theorem edge_covered (x y : Int) (cs : List Int) :
    value x cs * value y cs = 0 ↔ x ∈ cs ∨ y ∈ cs := by
  rw [Int.mul_eq_zero, value_zero, value_zero]

theorem full_rank_merge {M a b : Nat} (pos : 0 < M) (nested : b ≤ a) (bound : a ≤ M)
    (tied : M-1-a = M-1-b) : a = b ∨ (a = M ∧ b = M-1) := by omega

#print axioms value_zero
#print axioms edge_covered
#print axioms full_rank_merge
end CliqueCoverEvaluation
