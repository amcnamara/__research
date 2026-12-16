import Std

/-! For each selector, five unknown anchor bits and three further work bits
are a row of a public ten-bit permutation. A 1 on a leaf requires an equal
anchor pair either before or after the chosen second translation. -/
namespace ThreeChoicesForAShift

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def pick (j : Nat) := if j = 0 then 3 else if j = 1 then 12 else 24

def bit (x i : Nat) := (x >>> i) % 2

def allow (a d y k i j : Nat) : Bool :=
  (bit y k == 0) || (bit a i == bit a j) || (bit (a ^^^ d) i == bit (a ^^^ d) j)

def exposed (row y : Nat) : Bool :=
  let a := (row / 8) % 32
  let d := pick (row / 256)
  allow a d y 0 0 1 &&
  allow a d y 1 0 2 &&
  allow a d y 2 0 3 &&
  allow a d y 3 0 4 &&
  allow a d y 4 1 2 &&
  allow a d y 5 1 3 &&
  allow a d y 6 1 4 &&
  allow a d y 7 2 3 &&
  allow a d y 8 2 4 &&
  allow a d y 9 3 4

-- Little-endian byte tables. The two edges 03 and 13 are always exposed.
def table : Nat := 0x307101812209591858136348880090b2327443854464111612156644828292b4347584c24521545015172660c7463670d0f8c843032b1b5c1c5d4b6aca01317191bb0a4b2a2e1e5f1f5e0a6fcdc1d1f6d6f705c62763175655522402c787377797b6c6860267135250550423c7c7d7f87a7b8bcd6e2a1a5d5d1e4f6f4b4adafb3b7baa8e66e6bebcdcf9ad0c2cc4983d3d798daca82c98bb9bbaaf0eeeae9a369abe86af87abdbf4bc3c8c4d8c0d9dbcb89cec6d292dddfe3a9ecaefaf2c7e7edef00020406f3f78f978e969486939b5d570e4e1416594f392f2e1a3e2a2d3b373f0a081c3a333d535b5e5a1e4a4d5f8d9f9c8a909e999df9fb7ebedefefdff
def revTable : Nat := 0x201b30643075b3884b6833942b7643e633f457862615d407bb885478ab9b5480349b2506c51536e8b87c56f4b8674764d77724f6b6955414cc6545673c7525804598c667d678d7ec4c8827fbbc9bd804481c35e65467c8eb488bc60ba89c20e0a080d3075096d3634f933314af80b37350fcd680c4ef38f32f7cc706af6f2900591929e5a9fa2a0aaa8d2a1d599adae7aaf9d795c5f9cd0d4a7e4d1abe79b10152fac161429dd2ee5a6eb17dad695282c11dc571271e3deead8eddf94e9a41e231893201a27ec1ff598f419caa9cb262521a3e022e1e2ee9a97dbefa5e6fab013b11bbe24bffcc02ad92bc1fbe8fdce2dcfd3f01df11cfe3a963bff3cd73d

def byteAt (t i : Nat) := (t >>> (8*i)) % 256

def forward (x : Nat) :=
  let a := byteAt table (x / 4)
  a % 4 + 4 * bit x 0 + 8 * (a / 4 % 4) + 32 * bit x 1 + 64 * (a / 16)

def backward (y : Nat) :=
  let a := y % 4 + 4 * (y / 8 % 4) + 16 * (y / 64)
  4 * byteAt revTable a + bit y 2 + 2 * bit y 5

def spec (i : Nat) : Prop :=
  forward i < 1024 ∧ backward (forward i) = i ∧
  backward i < 1024 ∧ forward (backward i) = i ∧
  exposed i (forward i) = true

instance decSpec (i : Nat) : Decidable (spec i) := by unfold spec; infer_instance

private theorem check : ((List.range 1024).all fun i => decide (spec i)) = true := by
  decide +kernel

theorem permutation (i : Nat) (hi : i < 1024) : spec i :=
  of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

#print axioms permutation
end ThreeChoicesForAShift
