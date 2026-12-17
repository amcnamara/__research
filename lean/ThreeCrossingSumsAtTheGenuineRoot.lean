import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Int.Defs

/-! Three crossed bins with odd toggle counts change one parity. Independently
masked contributions cancel unless the full family of parities changes. -/
namespace ThreeCrossingSums

def cross (x y a b : Bool) : Bool :=
  ((x ^^ a) && (y ^^ b)) ^^ (x && y)

theorem activation (x y z : Bool) :
    (cross x y true true ^^ cross y z true true ^^ cross z x true true) = true := by
  cases x <;> cases y <;> cases z <;> rfl

def sign (a : Bool) : ℤ := if a then -1 else 1

def term (hit part coin : Bool) : ℤ :=
  sign coin * sign (hit && (part ^^ coin))

theorem localSum (hit part : Bool) :
    ∑ coin, term hit part coin = if hit then 2 * sign part else 0 := by
  cases hit <;> cases part <;> decide

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem masked (hit part : I → Bool) :
    ∑ coin : I → Bool, ∏ i, term (hit i) (part i) (coin i)
      = if ∀ i, hit i = true then
          2 ^ Fintype.card I * ∏ i, sign (part i) else 0 := by
  rw [← Fintype.prod_sum (fun i c => term (hit i) (part i) c)]
  simp_rw [localSum]
  split
  · rename_i all
    simp [all, prod_mul_distrib]
  · rename_i fail
    obtain ⟨j, hj⟩ := not_forall.mp fail
    exact prod_eq_zero (mem_univ j) (if_neg hj)

#print axioms activation
#print axioms masked
end ThreeCrossingSums
