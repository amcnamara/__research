import Mathlib.Data.Nat.Basic

/-!
The index of a bit of an exterior word is the subset of rows it uses,
encoded by a number from 0 to 31. In characteristic two wedge signs
are all positive. A four-column mask contributes one degree-four word
and nine possible degree-three words, one per deleted column.
-/
namespace SecondCoefficientOfTheTriangleTest

def wedge (c v : Nat) : Nat :=
  (if c &&& 1 = 0 then 0 else (v &&& 0x55555555) <<< 1) ^^^
  (if c &&& 2 = 0 then 0 else (v &&& 0x33333333) <<< 2) ^^^
  (if c &&& 4 = 0 then 0 else (v &&& 0x0f0f0f0f) <<< 4) ^^^
  (if c &&& 8 = 0 then 0 else (v &&& 0x00ff00ff) <<< 8) ^^^
  (if c &&& 16 = 0 then 0 else (v &&& 0x0000ffff) <<< 16)

def columns (a b : Nat) : List Nat :=
  [1+2*a+4*b, 1+8*a+16*b, 10, 20, 1, 2, 4, 8, 16]

def exterior : List Nat → Nat → Nat
  | [], _ => 1
  | c :: cs, s => if s % 2 = 0 then exterior cs (s/2) else wedge c (exterior cs (s/2))

def row (a b s : Nat) : Nat :=
  let cols := columns a b
  (List.range 9).foldl (fun v i =>
      let p := 1 <<< i
      if s &&& p = 0 then v
      else v ^^^ ((exterior cols (s-p)) <<< ((i+1)*32))) (exterior cols s)

def cover (s : Nat) : Bool :=
  [19,37,73,134,266,176,336].all (fun m => (s &&& m) != 0)

def cert (a b : Nat) (T : List Nat) : Prop :=
  T.all (fun s => !(cover s) && (List.range 9).countP (fun i =>
    (s &&& (1 <<< i)) != 0) == 4) = true ∧
  T.foldl (fun r s => r ^^^ row a b s) 0 = row a b 58

instance decCert (a b : Nat) (T : List Nat) : Decidable (cert a b T) := by
  unfold cert
  infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem allCases :
    cert 0 0 [43,57] ∧
    cert 1 0 [71,85,170,197,210,306,418] ∧
    cert 0 1 [71,85,210,306,312,325,464] ∧
    cert 1 1 [71,85,170,197,210,306,312,325,418,424,464] := by decide

#print axioms allCases
end SecondCoefficientOfTheTriangleTest
