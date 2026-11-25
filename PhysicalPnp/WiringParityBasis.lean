import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! The mixed coefficient in the determinant of a binary slice pencil.
Definite support parity makes this coefficient zero. We compute it after
three independent binary basis changes on the ternary EXACTLY-ONE and
COPY signatures. -/
namespace PhysicalPnp.WiringParityBasis

abbrev Binary (K : Type*) := Matrix Bool Bool K
abbrev Tensor (K : Type*) := Bool → Bool → Bool → K

def exactOne (K : Type*) [Zero K] [One K] : Tensor K := fun x y z =>
  if x.toNat+y.toNat+z.toNat=1 then 1 else 0

def copy (K : Type*) [Zero K] [One K] : Tensor K := fun x y z =>
  if x=y ∧ y=z then 1 else 0

def Supported [Zero K] (f : Tensor K) (p : Bool) : Prop :=
  ∀ x y z,((x ^^ y) ^^ z) ≠ p → f x y z=0

def Definite [Zero K] (f : Tensor K) : Prop := ∃ p,Supported f p

variable {K : Type*} [CommRing K]

def change (A B C : Binary K) (f : Tensor K) : Tensor K := fun x y z =>
  ∑ i : Bool,∑ j : Bool,∑ k : Bool,A x i*B y j*C z k*f i j k

theorem det_binary (A : Binary K) : A.det=A false false*A true true-A false true*A true false := by
  rw [←Matrix.det_submatrix_equiv_self finTwoEquiv A,Matrix.det_fin_two]
  rfl

def permanent (A : Binary K) := A false false*A true true+A false true*A true false

def mixed (f : Tensor K) := f false false false*f true true true + f false true true*f true false false -
  f false false true*f true true false - f false true false*f true false true

def pencil (f : Tensor K) (t : K) : Binary K := fun i j => f false i j+t*f true i j

theorem pencil_det (f : Tensor K) (t : K) :
    (pencil f t).det = Matrix.det (f false)+t*mixed f+t^2*Matrix.det (f true) := by
  simp only [det_binary,pencil,mixed]
  ring

theorem complement_zero (f : Tensor K) (definite : Definite f) (x y z : Bool) :
    f x y z*f (!x) (!y) (!z)=0 := by
  obtain ⟨p,h⟩ := definite
  by_cases same : ((x ^^ y) ^^ z)=p
  · have off : (((!x) ^^ (!y)) ^^ (!z)) ≠ p := by
      subst p; cases x <;> cases y <;> cases z <;> decide
    rw [h _ _ _ off,mul_zero]
  · rw [h _ _ _ same,zero_mul]

theorem mixed_zero (f : Tensor K) (h : Definite f) : mixed f=0 := by
  unfold mixed
  have a := complement_zero f h false false false
  have b := complement_zero f h false true true
  have c := complement_zero f h false false true
  have d := complement_zero f h false true false
  simp only [Bool.not_true,Bool.not_false] at a b c d
  rw [a,b,c,d]
  simp

theorem change_exactOne (A B C : Binary K) (x y z : Bool) :
    change A B C (exactOne K) x y z = A x true*B y false*C z false +
      A x false*B y true*C z false + A x false*B y false*C z true := by
  simp [change,exactOne,Fintype.sum_bool]
  ring

theorem change_copy (A B C : Binary K) (x y z : Bool) :
    change A B C (copy K) x y z = A x false*B y false*C z false+A x true*B y true*C z true := by
  simp [change,copy,Fintype.sum_bool,add_comm]

theorem mixed_exactOne (A B C : Binary K) :
    mixed (change A B C (exactOne K)) = -(2*A false false*A true false)*B.det*C.det := by
  simp only [mixed,change_exactOne,det_binary]
  ring

theorem mixed_copy (A B C : Binary K) :
    mixed (change A B C (copy K)) = permanent A*B.det*C.det := by
  simp only [mixed,change_copy,permanent,det_binary]
  ring

end PhysicalPnp.WiringParityBasis
