import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- One coefficient comparison per orbit of outside character masks.
The same event suffices even for the array parity chosen last.
A is the visible initial string, U its visible displacement, B the
outside character and D its count profile in the high labels. -/
namespace PublicCutProfile

open Finset

variable {B D A U : Type*} [Fintype A] [Fintype B] [Fintype U]

def score (cls : B → D) (g : A → B → ℚ) (shift : U → A → A)
    (F : U → A → D → ℚ) : ℚ :=
  ∑ u, ∑ a, ∑ b, F u a (cls b) * g a b * g (shift u a) b

theorem orbit (cls : B → D) (x y : B → ℚ) (F G : D → ℚ) (err : ℚ)
    (hx : ∑ b, (x b)^2 = 1) (hy : ∑ b, (y b)^2 = 1)
    (bound : ∀ d, |F d - G d| ≤ err) :
    (∑ b, F (cls b) * x b * y b) ≤ (∑ b, G (cls b) * x b * y b) + err := by
  have h : ∀ b, F (cls b) * x b * y b - G (cls b) * x b * y b ≤
      err / 2 * (x b ^ 2 + y b ^ 2) := by
    intro b
    obtain ⟨l, r⟩ := abs_le.mp (bound (cls b))
    have p := mul_nonneg (sub_nonneg.mpr r) (sq_nonneg (x b + y b))
    have q := mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (x b - y b))
    linarith only [p,q]
  have v := sum_le_sum (s := univ) fun b _ => h b
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, hx, hy] at v
  linarith only [v]

/-- Once the empirical error is bounded in the small alphabet no union
over the space of ordinary parities is needed. -/
theorem simultaneous (cls : B → D) (shift : U → A → A) (F G : U → A → D → ℚ)
    (err : ℚ) (bound : ∀ u a d, |F u a d - G u a d| ≤ err) :
    ∀ g : A → B → ℚ, (∀ a, ∑ b, (g a b)^2 = 1) →
      score cls g shift F ≤ score cls g shift G +
        (Fintype.card U : ℚ) * ((Fintype.card A : ℚ) * err) := by
  intro g hg
  have h := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun a _ => orbit cls (g a) (g (shift u a)) (F u a) (G u a)
      err (hg a) (hg (shift u a)) (bound u a)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  exact h

#print axioms PublicCutProfile.orbit
#print axioms PublicCutProfile.simultaneous

end PublicCutProfile
