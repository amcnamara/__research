import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! On one designated row of a matrix use ordinary subtraction.
    Over the binary field the two possible multiples are zero and
    the difference of the tag rows. -/
namespace RankOneTagIncidence

variable {V : Type*} [AddCommGroup V]

def edge (a t u w : V) : Prop := u - w = 0 ∨ u - w = a - t

/-- A row witnessing a nonedge suffices to give the two possible tags of
all common neighbors. The rest of the matrices need not be inspected. -/
theorem atMostTwo {a b t u v w : V}
    (h : ¬edge a b u v) (l : edge a t u w) (r : edge t b w v) :
    t = b + (u - v) ∨ t = a - (u - v) := by
  have eq : u - v = (u - w) + (w - v) := by abel
  rcases l with hl | hl <;> rcases r with hr | hr <;> rw [hl, hr] at eq
  · exact (h (Or.inl (by rw [eq, add_zero]))).elim
  · left; rw [eq]; abel
  · right; rw [eq]; abel
  · exact (h (Or.inr (by rw [eq]; abel))).elim

/-- In a triangle the choices of the multiple on the two new edges agree.
As this applies to every row, adjacent vertices from different nontrivial
cliques through one point cannot themselves be adjacent. -/
theorem sameChoice {a b t u v w : V}
    (at' : a ≠ t) (tb : t ≠ b) (h : edge a b u v)
    (l : edge a t u w) (r : edge t b w v) :
    (u - w = 0 ∧ w - v = 0) ∨ (u - w = a - t ∧ w - v = t - b) := by
  have eq : u - v = (u - w) + (w - v) := by abel
  rcases l with hl | hl <;> rcases r with hr | hr
  · exact .inl ⟨hl,hr⟩
  · rw [hl,hr,zero_add] at eq
    rcases h with zero | unit
    · exact (tb (sub_eq_zero.mp (eq.symm.trans zero))).elim
    · exact (at' (sub_left_inj.mp (unit.symm.trans eq))).elim
  · rw [hl,hr,add_zero] at eq
    rcases h with zero | unit
    · exact (at' (sub_eq_zero.mp (eq.symm.trans zero))).elim
    · exact (tb (sub_right_inj.mp (eq.symm.trans unit))).elim
  · exact .inr ⟨hl,hr⟩

#print axioms atMostTwo
#print axioms sameChoice
end RankOneTagIncidence
