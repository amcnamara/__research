import PhysicalPnp.WiringParityBasisEdge
import Mathlib.Data.ZMod.Basic

/-! Ordinary single-vertex bases and the small-characteristic cases. -/
namespace PhysicalPnp.WiringParityBasis

variable {K : Type*} [Field K]

theorem exactOne_odd : Supported (exactOne K) true := by
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [exactOne]

def hadamard (K : Type*) [Ring K] : Binary K := fun i j => if i && j then -1 else 1

theorem hadamard_det : (hadamard K).det= -2 := by
  rw [det_binary]; simp [hadamard]; ring

theorem hadamard_copy (x y z : Bool) :
    change (hadamard K) (hadamard K) (hadamard K) (copy K) x y z =
      if (x ^^ y) ^^ z then 0 else 2 := by
  cases x <;> cases y <;> cases z <;> simp [change_copy,hadamard] <;> ring

theorem copy_even_if_two_ne_zero (two : (2:K)≠0) :
    (hadamard K).det≠0 ∧ Supported (change (hadamard K) (hadamard K) (hadamard K) (copy K)) false := by
  refine ⟨by simpa [hadamard_det],?_⟩
  intro x y z off
  rw [hadamard_copy]
  cases h : (x ^^ y) ^^ z <;> simp_all

def shear (t : K) : Binary K := fun i j =>
  if i then (if j then 1 else 0) else (if j then t else 1)

theorem shear_det (t : K) : (shear t).det=1 := by simp [det_binary,shear]

/-- In characteristic three the same upper unitriangular shear may act
at all three clause ports and leave every entry unchanged. -/
theorem exactOne_shear_three (three : (3:K)=0) (t : K) :
    change (shear t) (shear t) (shear t) (exactOne K) = exactOne K := by
  have kill : t+t+t=0 := by linear_combination t*three
  funext x y z
  cases x <;> cases y <;> cases z <;> simp [change_exactOne,exactOne,shear,kill]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem prime_five (A : Binary (ZMod 5)) (unit : A.det≠0) :
    ¬(Definite (change A A A (exactOne (ZMod 5))) ∧
      Definite (change (dual A) (dual A) (dual A) (copy (ZMod 5)))) := common_basis A unit

end PhysicalPnp.WiringParityBasis
