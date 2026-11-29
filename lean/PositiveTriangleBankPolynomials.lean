import Mathlib.Tactic

/-! Homogeneous coefficient rows on a triangle. All finite certificate computations are over
integers. Evaluation and the positivity conclusion hold on the full real nonnegative cone. -/
namespace PauliBank

inductive Row : Nat → Type where
  | base : Int → Row 0
  | next {n : Nat} : Int → Row n → Row (n+1)
  deriving Repr

namespace Row

def zero : (n : Nat) → Row n
  | 0 => .base 0
  | n+1 => .next 0 (zero n)

def add : {n : Nat} → Row n → Row n → Row n
  | 0, .base x, .base y => .base (x+y)
  | _+1, .next x p, .next y q => .next (x+y) (add p q)

def scale (a : Int) : {n : Nat} → Row n → Row n
  | 0, .base x => .base (a*x)
  | _+1, .next x p => .next (a*x) (scale a p)

def timesZ : {n : Nat} → Row n → Row (n+1)
  | 0, .base x => .next x (.base 0)
  | _+1, .next x p => .next x (timesZ p)

def eval (y z : ℝ) : {n : Nat} → Row n → ℝ
  | 0, .base x => (x:ℝ)
  | n+1, .next x p => (x:ℝ)*z^(n+1) + y*eval y z p

def positive : {n : Nat} → Row n → Bool
  | 0, .base x => decide (0≤x)
  | _+1, .next x p => decide (0≤x) && positive p

@[simp] theorem eval_zero (y z : ℝ) (n : Nat) : eval y z (zero n) = 0 := by
  induction n with
  | zero => simp [zero, eval]
  | succ n ih => simp [zero,eval,ih]

@[simp] theorem eval_add (y z : ℝ) {n : Nat} (p q : Row n) :
    eval y z (add p q) = eval y z p + eval y z q := by
  induction p with
  | base a => cases q; simp [add,eval]
  | next a p ih => cases q; simp only [add,eval,Int.cast_add,ih]; ring

@[simp] theorem eval_scale (y z : ℝ) (a : Int) {n : Nat} (p : Row n) :
    eval y z (scale a p) = a * eval y z p := by
  induction p with
  | base _ => simp [scale,eval]
  | next x p ih => simp only [scale,eval,Int.cast_mul,ih]; ring

@[simp] theorem eval_timesZ (y z : ℝ) {n : Nat} (p : Row n) :
    eval y z (timesZ p) = z * eval y z p := by
  induction p with
  | base a => simp [timesZ,eval]; ring
  | next a p ih => simp only [timesZ,eval,ih,pow_succ]; ring

theorem eval_nonneg {y z : ℝ} (hy : 0≤y) (hz : 0≤z) {n : Nat} (p : Row n)
    (hp : positive p = true) : 0 ≤ eval y z p := by
  induction p with
  | base a =>
    have ha : 0 ≤ a := by simpa [positive] using hp
    simpa [eval] using (Int.cast_nonneg.mpr ha : (0:ℝ) ≤ (a:ℝ))
  | next a p ih =>
    simp only [positive,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact add_nonneg (mul_nonneg (Int.cast_nonneg.mpr hp.1) (pow_nonneg hz _))
      (mul_nonneg hy (ih hp.2))

end Row

inductive Triangle : Nat → Type where
  | base : Int → Triangle 0
  | next {n : Nat} : Row (n+1) → Triangle n → Triangle (n+1)
  deriving Repr

namespace Triangle

def add : {n : Nat} → Triangle n → Triangle n → Triangle n
  | 0, .base a, .base b => .base (a+b)
  | _+1, .next a p, .next b q => .next (Row.add a b) (add p q)

def scale (a : Int) : {n : Nat} → Triangle n → Triangle n
  | 0, .base x => .base (a*x)
  | _+1, .next r p => .next (Row.scale a r) (scale a p)

def timesY : {n : Nat} → Triangle n → Triangle (n+1)
  | 0, .base x => .next (.next 0 (.base x)) (.base 0)
  | _+1, .next r p => .next (.next 0 r) (timesY p)

def timesZ : {n : Nat} → Triangle n → Triangle (n+1)
  | 0, .base x => .next (.next x (.base 0)) (.base 0)
  | _+1, .next r p => .next (Row.timesZ r) (timesZ p)

def timesX {n : Nat} (p : Triangle n) : Triangle (n+1) := .next (Row.zero _) p

def linear (a b c : Int) {n : Nat} (p : Triangle n) : Triangle (n+1) :=
  add (scale a (timesX p)) (add (scale b (timesY p)) (scale c (timesZ p)))

def eval (x y z : ℝ) : {n : Nat} → Triangle n → ℝ
  | 0, .base a => (a:ℝ)
  | _+1, .next r p => Row.eval y z r + x*eval x y z p

def positive : {n : Nat} → Triangle n → Bool
  | 0, .base a => decide (0≤a)
  | _+1, .next r p => Row.positive r && positive p

@[simp] theorem eval_add (x y z : ℝ) {n : Nat} (p q : Triangle n) :
    eval x y z (add p q) = eval x y z p + eval x y z q := by
  induction p with
  | base _ => cases q; simp [add,eval]
  | next r p ih => cases q; simp only [add,eval,Row.eval_add,ih]; ring

@[simp] theorem eval_scale (x y z : ℝ) (a : Int) {n : Nat} (p : Triangle n) :
    eval x y z (scale a p) = a * eval x y z p := by
  induction p with
  | base _ => simp [scale,eval]
  | next r p ih => simp only [scale,eval,Row.eval_scale,ih]; ring

@[simp] theorem eval_timesX (x y z : ℝ) {n : Nat} (p : Triangle n) :
    eval x y z (timesX p) = x * eval x y z p := by simp [timesX,eval]

@[simp] theorem eval_timesY (x y z : ℝ) {n : Nat} (p : Triangle n) :
    eval x y z (timesY p) = y * eval x y z p := by
  induction p with
  | base a => simp [timesY,eval,Row.eval]
  | next r p ih => simp only [timesY,eval,Row.eval,Int.cast_zero,zero_mul,zero_add,ih]; ring

@[simp] theorem eval_timesZ (x y z : ℝ) {n : Nat} (p : Triangle n) :
    eval x y z (timesZ p) = z * eval x y z p := by
  induction p with
  | base a => simp [timesZ,eval,Row.eval]; ring
  | next r p ih => simp only [timesZ,eval,Row.eval_timesZ,ih]; ring

@[simp] theorem eval_linear (x y z : ℝ) (a b c : Int) {n : Nat} (p : Triangle n) :
    eval x y z (linear a b c p) = (a*x+b*y+c*z)*eval x y z p := by
  simp only [linear,eval_add,eval_scale,eval_timesX,eval_timesY,eval_timesZ]; ring

theorem eval_nonneg {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    {n : Nat} (p : Triangle n) (hp : positive p = true) : 0 ≤ eval x y z p := by
  induction p with
  | base a =>
    have ha : 0 ≤ a := by simpa [positive] using hp
    simpa [eval] using (Int.cast_nonneg.mpr ha : (0:ℝ) ≤ (a:ℝ))
  | next r p ih =>
    simp only [positive,Bool.and_eq_true] at hp
    exact add_nonneg (Row.eval_nonneg hy hz r hp.1) (mul_nonneg hx (ih hp.2))

end Triangle
end PauliBank
