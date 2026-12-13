import Std

/-! The two-product module that kills every affine test in one split component. -/
namespace MeasuredAffinePlaneKernel

-- Each digit is a + 2*b, with basis 1, w and w^2 = 1+w.
def fmul (x y : Nat) :=
  let z := x * (y%2) ^^^ ((2*x) * (y/2))
  if z < 4 then z else z ^^^ 7

def coord (z i : Nat) := z / (4^i) % 4

-- The two products are packed into a nibble. Linear columns run from low bit to high.
def shape (z : Nat) :=
  let prod := fmul (coord z 0) (coord z 1) + 4 * fmul (coord z 2) (coord z 3)
  [1,3,15,10,4,4,5,1].zipIdx.foldl (fun r p => r ^^^ (p.1 * (z / (2^p.2) % 2))) prod

def active (z : Nat) := z/64 == 0 || z/64 == 3

def roots (rhs : Nat) :=
  (List.range 256).filter fun z => active z && shape z == rhs

def eight : List Nat := [9,11,57,59,220,223,252,255]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem transfer : roots 8 = [] ∧ roots 9 = eight := by decide +kernel

def affine (z j i : Nat) := if i == 0 then 1 else coord z (j+i-1)
def moment (xs : List Nat) (i j : Nat) :=
  xs.foldl (fun s z => s ^^^ fmul (affine z 0 i) (affine z 2 j)) 0

theorem allNine (i j : Fin 3) : moment (roots 9) i.val j.val = 0 := by
  rw [transfer.2]
  revert i j
  decide +kernel

#print axioms transfer
#print axioms allNine
end MeasuredAffinePlaneKernel
