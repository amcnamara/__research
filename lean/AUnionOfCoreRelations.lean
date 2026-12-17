import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A uniform sum of any family of binary core proofs uses each row
in their union with probability one half. The statements allow dependent
generators and an exceptional set of fixed endpoints. -/
namespace CoreRelations
open Finset

variable {A I : Type*} [AddGroup A] [Fintype A]

def bit (x : ZMod 2) : ℕ := if x = 0 then 0 else 1

theorem half (f : A → ZMod 2) (add : ∀ a b, f (a+b) = f a + f b)
    (live : ∃ x, f x ≠ 0) :
    2 * (∑ x, bit (f x)) = Fintype.card A := by
  obtain ⟨a, ha⟩ := live
  have flip : ∀ s t : ZMod 2, t ≠ 0 → bit s + bit (s+t) = 1 := by decide
  have e := Equiv.sum_comp (Equiv.addRight a) (fun x => bit (f x))
  rw [two_mul]
  calc
    _ = ∑ x, (bit (f x) + bit (f (x+a))) := by
      rw [sum_add_distrib]
      exact congrArg ((∑ x, bit (f x)) + ·) e.symm
    _ = ∑ _x : A, (1 : ℕ) := sum_congr rfl fun x _ => by rw [add, flip _ _ ha]
    _ = _ := by simp

theorem charge (rows : Finset I) (f : I → A → ZMod 2)
    (add : ∀ i a b, f i (a+b) = f i a + f i b)
    (live : ∀ i ∈ rows, ∃ x, f i x ≠ 0)
    (K : ℕ) (small : ∀ x, (∑ i ∈ rows, bit (f i x)) ≤ K) :
    rows.card ≤ 2*K := by
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A))
  calc
    _ = ∑ _i ∈ rows, Fintype.card A := by simp
    _ = ∑ i ∈ rows, 2 * ∑ x, bit (f i x) :=
      sum_congr rfl fun i hi => (half (f i) (add i) (live i hi)).symm
    _ = 2 * (∑ x, ∑ i ∈ rows, bit (f i x)) := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * (∑ _x : A, K) := Nat.mul_le_mul_left 2 (sum_le_sum fun x _ => small x)
    _ = _ := by simp; ring

theorem greedy (h total seeds added : ℕ)
    (large : added * (8*h) ≤ total)
    (price : total ≤ 2*(h * (seeds + 2*added))) :
    total ≤ 4*h*seeds := by
  have e : 2*(2*(h * (seeds + 2*added))) = 4*h*seeds + added*(8*h) := by ring
  omega

#print axioms half
#print axioms charge
#print axioms greedy
end CoreRelations
