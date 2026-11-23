import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-! Sparse Boolean phases. The empty monomial is one, and the empty phase is zero. -/

namespace PhysicalPnp.CubicEncoding

abbrev Phase (α : Type*) := List (List α)

def eval {α : Type*} (p : Phase α) (a : α → Bool) : Bool :=
  p.foldr (fun m b => xor (m.all a) b) false

def sign (b : Bool) : ℤ := if b then -1 else 1

def gap {α : Type*} [Fintype α] [DecidableEq α] (p : Phase α) : ℤ :=
  ∑ a : α → Bool, sign (eval p a)

def degreeLE {α : Type*} (p : Phase α) (d : ℕ) : Prop := ∀ m ∈ p, m.length ≤ d

def relabel {α β : Type*} (f : α → β) (p : Phase α) : Phase β := p.map (List.map f)

@[simp] theorem eval_cons {α : Type*} (m : List α) (p : Phase α) (a : α → Bool) :
    eval (m :: p) a = xor (m.all a) (eval p a) := rfl

@[simp] theorem eval_nil {α : Type*} (a : α → Bool) : eval [] a = false := rfl

theorem eval_append {α : Type*} (p r : Phase α) (a : α → Bool) :
    eval (p ++ r) a = xor (eval p a) (eval r a) := by
  induction p with
  | nil => simp
  | cons m p ih => simp [ih, Bool.xor_assoc]

@[simp] theorem eval_relabel {α β : Type*} (f : α → β) (p : Phase α) (a : β → Bool) :
    eval (relabel f p) a = eval p (a ∘ f) := by
  induction p with
  | nil => rfl
  | cons m p ih => simp [relabel, Function.comp_def] at ih ⊢; exact ih

theorem sign_xor (x y : Bool) : sign (xor x y) = sign x * sign y := by
  cases x <;> cases y <;> decide

end PhysicalPnp.CubicEncoding
