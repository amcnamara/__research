import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-!
Localize integer evaluations without dividing by a history mass.
The evaluation on the same history may have zero or negative mass.
-/

namespace MassOneAfterAParityHistory

variable {X I : Type}
abbrev Table (X : Type) := (X → ℚ) →ₗ[ℚ] ℚ

def moved (z w : Table X) (e : X → ℚ) (f : X → ℚ) :=
  z (e * f) + (1 - z e) * w f

theorem mass (z w : Table X) (e : X → ℚ) (hw : w 1 = 1) :
    moved z w e 1 = 1 := by simp [moved,hw]

theorem localized (z w : Table X) (e : X → ℚ) (f : X → ℚ)
    (b : ℚ)
    (first : w f = b) (second : moved z w e f = b) :
    z (e * (f - b • 1)) = 0 := by
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul]
  unfold moved at second
  rw [first] at second
  have h : z (e*f) = b - (1 - z e)*b := eq_sub_of_add_eq second
  rw [h]
  ring

def integral (x : ℚ) : Prop := ∃ n : ℤ, x = (n : ℚ)

theorem pay (z w : Table X) (e f : X → ℚ)
    (he : integral (z e)) (hw : integral (w f)) (hm : integral (moved z w e f)) :
    integral (z (e*f)) := by
  obtain ⟨v,hv⟩ := he
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hm
  simp only [moved,hv,ha] at hb
  exact ⟨b-(1-v)*a, by simp [eq_sub_of_add_eq hb]⟩

theorem collapse (e : X → ℚ) (idemp : e*e=e) (f g : X → ℚ) :
    (e*f)*(e*g) = e*(f*g) := by rw [mul_mul_mul_comm, idemp]

theorem divided (e : X → ℚ) (bit : ∀ x, e x = 0 ∨ e x = 1)
    (a : ℚ → ℚ) (zero : a 0 = 0) (f : X → ℚ) :
    (fun x => a ((e*f) x)) = e * fun x => a (f x) := by
  funext x
  rcases bit x with h|h <;> simp [h,zero]

theorem budget (s : Finset I) (k w : I → ℕ) (b : ℕ)
    (pos : ∀ i ∈ s, 1 ≤ w i) :
    ∑ i ∈ s, k i * (b * w i + b) ≤ (2*b)*∑ i ∈ s, k i*w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hb : b ≤ b*w i := by simpa using Nat.mul_le_mul_left b (pos i hi)
  calc
    _ ≤ k i * (b * w i + b * w i) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
    _ = _ := by ring

#print axioms mass
#print axioms localized
#print axioms pay
#print axioms collapse
#print axioms divided
#print axioms budget
end MassOneAfterAParityHistory
