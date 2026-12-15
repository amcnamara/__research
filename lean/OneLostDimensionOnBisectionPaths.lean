import Std

namespace OneLostDimensionOnBisectionPaths

structure Port where
  bit : Bool
  shift : Bool

def term (x : Bool) (a : Port) : Bool := (x ^^ a.shift) && a.bit

def segment (x h : Bool) (a b : Port) : Bool :=
  (a.bit && (x ^^ h ^^ a.shift)) ^^ (h && (a.bit ^^ b.bit)) ^^
    (b.bit && (h ^^ x ^^ b.shift))

theorem cancel (x h : Bool) (a b : Port) :
    segment x h a b = (term x a ^^ term x b) := by
  cases a with
  | mk u s =>
    cases b with
    | mk v t =>
      revert x h u s v t
      decide

def path (x tail : Bool) (a b : Port) : List (Bool × Port) → Bool
  | [] => segment x tail a b
  | (h,c)::rest => segment x h a c ^^ path x tail c b rest

theorem endpoints (x tail : Bool) (a b : Port) (rest : List (Bool × Port)) :
    path x tail a b rest = (term x a ^^ term x b) := by
  induction rest generalizing a with
  | nil => exact cancel _ _ _ _
  | cons pair rest ih =>
    obtain ⟨h,c⟩ := pair
    rw [path,cancel,ih, Bool.xor_assoc, ← Bool.xor_assoc (term x c)]
    simp

theorem whole (n s q m : Nat) (size : m+m=n) (large : 2 ≤ m)
    (cap : n ≤ s + q*m) (loss : s+q ≤ 2) :
    s=0 ∧ q=2 := by
  have few : q=0 ∨ q=1 ∨ q=2 := by omega
  rcases few with rfl | rfl | rfl
  · rw [Nat.zero_mul] at cap
    omega
  · rw [Nat.one_mul] at cap
    omega
  · omega

theorem maximumSide (m k a cut L : Nat) (margin : 3*k < L)
    (fit : 2+L*a+3*cut ≤ 2+L*m+3*k) : a ≤ m := by
  by_cases h : m+1 ≤ a
  · have reach := Nat.mul_le_mul_left L h
    rw [Nat.mul_succ] at reach
    omega
  · omega

theorem balanced (m k a b cut L : Nat) (sizes : a + b = m + m)
    (margin : 3*k < L) :
    (2+L*a+3*cut ≤ 2+L*m+3*k ∧ 2+L*b+3*cut ≤ 2+L*m+3*k) ↔
    a = m ∧ b = m ∧ cut ≤ k := by
  constructor
  · rintro ⟨left,right⟩
    have la := maximumSide _ _ _ _ _ margin left
    have rb := maximumSide _ _ _ _ _ margin right
    have am : a=m := by omega
    rw [am] at left
    omega
  · rintro ⟨rfl,rfl,ok⟩
    omega

#print axioms endpoints
#print axioms whole
#print axioms balanced

end OneLostDimensionOnBisectionPaths
