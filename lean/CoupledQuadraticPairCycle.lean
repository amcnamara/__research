import Std

/-! Count directed cycles of the two-output quadratic gate at both target signs. -/
namespace CoupledQuadraticPair

inductive State | z | x | y | xy deriving DecidableEq
open State

def pair : Bool → Bool → State
  | false, false => z
  | true, false => x
  | false, true => y
  | true, true => xy

abbrev Matrix := State → State → Nat

def cell (last flip a b c : Bool) (i j : State) : Nat :=
  let incoming := pair (a && b) (((!a) && c) ^^ flip)
  let outgoing := if last then pair (a ^^ b ^^ c) b else pair a (a ^^ c)
  if i = incoming ∧ j = outgoing then 1 else 0

def table (last flip : Bool) : Matrix := fun i j =>
  let f := fun a b c => cell last flip a b c i j
  f false false false + f false false true + f false true false + f false true true +
  f true false false + f true false true + f true true false + f true true true

def mul (a b : Matrix) : Matrix := fun i j =>
  a i z * b z j + a i x * b x j + a i y * b y j + a i xy * b xy j

def trace (a : Matrix) := a z z + a x x + a y y + a xy xy

def shape (u v : Nat) : Matrix
  | z, z => u
  | z, x | z, xy => v
  | x, x | x, xy => 1
  | y, y => u
  | _, _ => 0

theorem base : table false false = shape 2 1 := by
  funext i j
  cases i <;> cases j <;> decide

theorem step (u v : Nat) : mul (shape u v) (table false false) = shape (u * 2) (u + v) := by
  rw [base]
  funext i j
  cases i <;> cases j <;> simp [mul, shape]

def rows : Nat → Matrix
  | 0 => table false false
  | n+1 => mul (rows n) (table false false)

theorem path (n : Nat) : ∃ v, rows n = shape (2^(n+1)) v := by
  induction n with
  | zero => exact ⟨1, base⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨2^(n+1) + v, by rw [rows, hv, step, Nat.pow_succ 2 (n+1)]⟩

theorem close (u v : Nat) (flip : Bool) :
    trace (mul (shape u v) (table true flip)) = if flip then 0 else 3 * u := by
  cases flip <;> simp [trace, mul, shape, table, cell, pair] <;> omega

/-- n+1 ordinary edges followed by one distinguished edge, including a two-cycle. -/
theorem bothSigns (n : Nat) (flip : Bool) :
    trace (mul (rows n) (table true flip)) = if flip then 0 else 3 * 2^(n+1) := by
  obtain ⟨v, h⟩ := path n
  rw [h, close]

#print axioms base
#print axioms path
#print axioms bothSigns
end CoupledQuadraticPair
