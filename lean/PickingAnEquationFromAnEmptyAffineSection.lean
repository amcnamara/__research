import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A list of equations determined by a gate and the current space alone.
The avoided affine section can be chosen after the list is fixed.
We sum unnormalized signs. Weight and list size have no rounding error. -/
namespace SectionMenu
open scoped Classical
open Finset

variable {A X : Type*} [AddCommGroup A]

/-- In coordinates of the current space, A consists of the binary
linear forms, with their signs evaluated on X. -/
structure Signs (A X : Type*) [AddCommGroup A] where
  f : A → X → ℝ
  neutral : ∀ x, f 0 x = 1
  add : ∀ a b x, f (a+b) x = f a x * f b x
  inv : ∀ a : A, a + a = 0
  separates : ∀ x y, x ≠ y → ∃ a, f a x ≠ f a y

namespace Signs
variable (C : Signs A X)

theorem square (a : A) (x : X) : C.f a x * C.f a x = 1 := by
  rw [← C.add, C.inv, C.neutral]

theorem amp (a : A) (x : X) : |C.f a x| = 1 := by
  have h := C.square a x
  rcases le_total 0 (C.f a x) with q|q
  · rw [abs_of_nonneg q]
    nlinarith
  · rw [abs_of_nonpos q]
    nlinarith

theorem orth (T : Finset A) (cl : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    {x y : X} (diff : ∃ a ∈ T, C.f a x ≠ C.f a y) :
    ∑ b ∈ T, C.f b x * C.f b y = 0 := by
  obtain ⟨a,ha,ne⟩ := diff
  have neg : C.f a x * C.f a y = -1 := by
    have z : (C.f a x - C.f a y) * (C.f a x + C.f a y) = 0 := by
      nlinarith [C.square a x, C.square a y]
    have u := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne)
    nlinarith [C.square a x, congrArg (fun r : ℝ => r * C.f a x) u]
  have perm : (∑ b ∈ T, C.f b x * C.f b y) =
      ∑ b ∈ T, -(C.f b x * C.f b y) := by
    refine sum_bij (fun b _ => a + b) (fun b hb => cl a ha b hb)
      (fun _ _ _ _ eq => add_left_cancel eq) ?_ ?_
    · intro b hb
      exact ⟨a+b, cl a ha b hb, by change a + (a + b) = b; rw [← add_assoc,C.inv,zero_add]⟩
    · intro b _
      rw [C.add, C.add]
      calc
        _ = -(C.f a x * C.f a y) * (C.f b x * C.f b y) := by rw [neg]; ring
        _ = _ := by ring
  rw [sum_neg_distrib] at perm
  linarith

def mass (E : Finset X) (a : A) : ℝ := ∑ x ∈ E, C.f a x

/-- T is the space of equations of the hidden section through y.
Only closure and the separation of each error from y are needed. -/
theorem weight (E : Finset X) (T : Finset A)
    (cl : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    {y : X} (avoid : ∀ x ∈ E, ∃ a ∈ T, C.f a x ≠ C.f a y) :
    ∑ a ∈ T, C.mass E a * C.f a y = 0 := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero (fun x hx => C.orth T cl (avoid x hx))

theorem charge (E : Finset X) (T : Finset A) (zero : (0 : A) ∈ T)
    (cl : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    {y : X} (avoid : ∀ x ∈ E, ∃ a ∈ T, C.f a x ≠ C.f a y)
    (pos : (0 : ℝ) < E.card) (R : ℝ) (many : (T.card : ℝ) ≤ R) :
    ∃ a ∈ T, a ≠ 0 ∧ (E.card : ℝ) ≤ R * |C.mass E a| := by
  have z := C.weight E T cl avoid
  rw [← add_sum_erase _ _ zero, C.neutral, mul_one] at z
  have head : C.mass E 0 = (E.card : ℝ) := by simp [mass,C.neutral]
  rw [head] at z
  have lower : (E.card : ℝ) ≤ ∑ a ∈ T.erase 0, |C.mass E a| := by
    rw [show (E.card : ℝ) = |∑ a ∈ T.erase 0, C.mass E a * C.f a y| by
          rw [show (∑ a ∈ T.erase 0, C.mass E a * C.f a y) = -(E.card : ℝ)
              by linarith, abs_neg, abs_of_pos pos]]
    simpa only [abs_mul, C.amp, mul_one] using
      abs_sum_le_sum_abs (fun a => C.mass E a * C.f a y) (T.erase 0)
  have ne : (T.erase 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at lower
    linarith
  obtain ⟨a,ha,max⟩ := exists_max_image (T.erase 0) (fun a => |C.mass E a|) ne
  refine ⟨a, (mem_erase.mp ha).2, (mem_erase.mp ha).1, lower.trans ?_⟩
  calc
    _ ≤ ∑ _b ∈ T.erase 0, |C.mass E a| := sum_le_sum max
    _ = ((T.erase 0).card : ℝ) * |C.mass E a| := by simp
    _ ≤ _ := by
      have c : ((T.erase 0).card : ℝ) ≤ (T.card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (erase_subset _ _))
      exact mul_le_mul_of_nonneg_right (c.trans many) (abs_nonneg _)

variable [Fintype A]

theorem energy (E : Finset X) :
    ∑ a, C.mass E a ^ 2 = (E.card : ℝ) * Fintype.card A := by
  have pairs (x y : X) : (∑ a, C.f a x * C.f a y) =
      if x = y then (Fintype.card A : ℝ) else 0 := by
    split
    next eq => subst y; simp [C.square]
    next ne =>
      obtain ⟨a,ha⟩ := C.separates x y ne
      exact C.orth univ (fun _ _ _ _ => mem_univ _) ⟨a,mem_univ _,ha⟩
  simp only [mass,pow_two,sum_mul_sum]
  rw [sum_comm]
  have aux (x : X) (hx : x ∈ E) : (∑ a, ∑ y ∈ E, C.f a x * C.f a y) =
      (Fintype.card A : ℝ) := by
    rw [sum_comm]
    simp_rw [pairs]
    simp [sum_ite_eq,hx]
  calc
    _ = ∑ _x ∈ E, (Fintype.card A : ℝ) := sum_congr rfl
      aux
    _ = _ := by simp

noncomputable def menu (E : Finset X) (R : ℝ) : Finset A :=
  univ.filter (fun a => a ≠ 0 ∧ (E.card : ℝ) ≤ R * |C.mass E a|)

theorem cost (E : Finset X) (R : ℝ) (pos : (0 : ℝ) < E.card) :
    ((C.menu E R).card : ℝ) * E.card ≤ R^2 * (Fintype.card A : ℝ) := by
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _a ∈ C.menu E R, (E.card : ℝ)^2 := by simp; ring
    _ ≤ ∑ a ∈ C.menu E R, R^2 * (C.mass E a)^2 := by
      refine sum_le_sum (fun a ha => ?_)
      have bound := (mem_filter.mp ha).2.2
      have sq := pow_le_pow_left₀ pos.le bound 2
      rwa [mul_pow, sq_abs] at sq
    _ ≤ ∑ a, R^2 * (C.mass E a)^2 := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun a _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by rw [← mul_sum,C.energy]; ring

end Signs
end SectionMenu

#print axioms SectionMenu.Signs.charge
#print axioms SectionMenu.Signs.cost
