import Std

/- Ordered pairs for the weighted quadratic pin. Coefficients lie in F₂. -/
namespace WeightedPairPin

abbrev Pair := Bool × Bool

def prod (x : Pair) := x.1 && x.2

def odd : List Pair → Bool
  | [] => false
  | x :: xs => xor (prod x) (odd xs)

def other (x y : Pair) : Bool := !prod x && !prod y && !(x == y)

/-- Sum over a pivot, with the other-good operator before it, an
unrestricted move at it, and equality thereafter. -/
def pivotSum : List Pair → List Pair → Bool
  | x :: xs, y :: ys => xor (xs == ys) (other x y && pivotSum xs ys)
  | _, _ => false

private theorem head (x y : Pair) (a b same p : Bool)
    (u : xor (prod x) a = true) (v : xor (prod y) b = true)
    (eq : same = true → a = b)
    (step : a = true → b = true → p = same) :
    xor same (other x y && p) = ((x == y) && same) := by
  revert step eq v u
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  revert p same b a x₁ x₂ y₁ y₂
  set_option maxRecDepth 4096 in decide

theorem support (xs ys : List Pair) (u : odd xs = true) (v : odd ys = true) :
    pivotSum xs ys = (xs == ys) := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have eq : (xs == ys) = true → odd xs = odd ys :=
        fun e => congrArg odd (eq_of_beq e)
      have h := head x y (odd xs) (odd ys) (xs == ys) (pivotSum xs ys)
        u v eq (ih ys)
      simpa [pivotSum] using h

theorem diagonal_cancels (xs ys : List Pair) (u : odd xs = true) (v : odd ys = true) :
    xor (xs == ys) (pivotSum xs ys) = false := by
  rw [support xs ys u v]
  cases (xs == ys) <;> rfl

variable {α : Type}

def total (f : α → Bool) : List α → Bool
  | [] => false
  | a :: w => xor (f a) (total f w)

theorem linear (f g : α → Bool) (w : List α) :
    total (fun a => xor (f a) (g a)) w = xor (total f w) (total g w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [total, ih]
    generalize f a = x, g a = y, total f w = s, total g w = t
    revert x y s t
    decide

variable [DecidableEq α]

def hit (a : α) (v : α) : Bool := decide (v = a)

def boundary : List (α × α) → α → Bool
  | [], _ => false
  | e :: es, v => xor (xor (hit e.1 v) (hit e.2 v)) (boundary es v)

theorem transfer (w : List α) (one : ∀ v, total (hit v) w = true)
    (root top : α) (es : List (α × α)) (bit : Bool)
    (localRule : ∀ v, boundary es v = xor (hit root v) (bit && hit top v)) :
    bit = true := by
  have zero : total (boundary es) w = false := by
    clear localRule
    induction es with
    | nil =>
      clear one
      induction w with
      | nil => rfl
      | cons a w ih => simp [total, boundary] at ih ⊢; exact ih
    | cons e es ih =>
      change total (fun v => xor (xor (hit e.1 v) (hit e.2 v)) (boundary es v)) w = false
      rw [linear, linear, one, one, ih]
      rfl
  cases bit with
  | true => rfl
  | false =>
    have h : boundary es = hit root := by
      funext v
      rw [localRule]
      simp
    rw [h, one] at zero
    contradiction

#print axioms support
#print axioms diagonal_cancels
#print axioms transfer
end WeightedPairPin
