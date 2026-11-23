import PhysicalPnp.CubicEncodingPhase
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! A Boolean shift derivative of any sparse quadratic phase is affine.
The coefficients below are executable and allow repeated variables and terms. -/

namespace PhysicalPnp.PhaseDerivative

open CubicEncoding

structure Affine (α : Type*) where
  constant : Bool
  coefficient : α → Bool

namespace Affine

def value {α} [Fintype α] (f : Affine α) (x : α → Bool) : ℤ :=
  sign f.constant * ∏ i, sign (f.coefficient i && x i)

def const {α} (b : Bool) : Affine α := ⟨b, fun _ => false⟩

def coordinate {α} [DecidableEq α] (i : α) (b : Bool) : Affine α :=
  ⟨false, fun j => if j = i then b else false⟩

def add {α} (f g : Affine α) : Affine α :=
  ⟨xor f.constant g.constant, fun i => xor (f.coefficient i) (g.coefficient i)⟩

@[simp] theorem value_const {α} [Fintype α] (b : Bool) (x : α → Bool) :
    (const b).value x = sign b := by simp [value, const, sign]

@[simp] theorem value_coordinate {α} [Fintype α] [DecidableEq α] (i : α) (b : Bool) (x : α → Bool) :
    (coordinate i b).value x = sign (b && x i) := by
  unfold coordinate value
  simp only [show sign false = 1 by rfl, one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, sign]
  · simp

@[simp] theorem value_add {α} [Fintype α] (f g : Affine α) (x : α → Bool) :
    (f.add g).value x = f.value x * g.value x := by
  have bit (a b v : Bool) : sign ((xor a b) && v) = sign (a && v) * sign (b && v) := by
    cases a <;> cases b <;> cases v <;> decide
  simp only [add, value, sign_xor, bit, Finset.prod_mul_distrib]
  ring

end Affine

def shifted {α} (x shift : α → Bool) (i : α) : Bool := xor (x i) (shift i)

/-- Coefficients contributed by a single shifted monomial. For i=j the
two linear terms cancel, as required by idempotence of Boolean products. -/
def derivativeTerm {α} [DecidableEq α] (shift : α → Bool) : List α → Affine α
  | [] => .const false
  | [i] => .const (shift i)
  | [i,j] => (Affine.const (α := α) (shift i && shift j)).add
      ((Affine.coordinate i (shift j)).add (.coordinate j (shift i)))
  | _ => .const false

def coefficients {α} [DecidableEq α] (p : Phase α) (shift : α → Bool) : Affine α :=
  p.foldr (fun m f => (derivativeTerm shift m).add f) (.const false)

private theorem term_derivative {α} [Fintype α] [DecidableEq α] (shift x : α → Bool)
    (m : List α) (hm : m.length ≤ 2) :
    (derivativeTerm shift m).value x = sign (xor (m.all x) (m.all (shifted x shift))) := by
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
  · simp [derivativeTerm]
  · simp only [derivativeTerm, Affine.value_const, List.all_cons, List.all_nil, Bool.and_true, shifted]
    cases x i <;> cases shift i <;> rfl
  · simp only [derivativeTerm, Affine.value_add, Affine.value_const, Affine.value_coordinate,
      List.all_cons, List.all_nil, Bool.and_true, shifted]
    cases x i <;> cases x j <;> cases shift i <;> cases shift j <;> decide
  · simp at hm

theorem coefficients_correct {α} [Fintype α] [DecidableEq α] (p : Phase α)
    (degree : degreeLE p 2) (shift x : α → Bool) :
    (coefficients p shift).value x = sign (xor (eval p x) (eval p (shifted x shift))) := by
  induction p with
  | nil => simp [coefficients]
  | cons m tail ih =>
    have small := degree m (List.mem_cons_self ..)
    have rest : degreeLE tail 2 := fun t ht => degree t (List.mem_cons_of_mem _ ht)
    change ((derivativeTerm shift m).add (coefficients tail shift)).value x = _
    rw [Affine.value_add, term_derivative shift x m small, ih rest]
    simp only [eval_cons, sign_xor]
    ring

theorem quadratic_derivative {α : Type*} [Fintype α] [DecidableEq α]
    (p : Phase α) (degree : degreeLE p 2) (shift : α → Bool) :
    ∃ (c : Bool) (a : α → Bool), ∀ x : α → Bool,
      sign (xor (eval p x) (eval p (fun i => xor (x i) (shift i)))) =
        sign c * ∏ i, sign (a i && x i) :=
  ⟨(coefficients p shift).constant, (coefficients p shift).coefficient,
    fun x => (coefficients_correct p degree shift x).symm⟩

def linearTerm {α} [DecidableEq α] : List α → Affine α
  | [] => .const true
  | [i] => .coordinate i true
  | _ => .const false

def linearCoefficients {α} [DecidableEq α] (p : Phase α) : Affine α :=
  p.foldr (fun m f => (linearTerm m).add f) (.const false)

theorem linearCoefficients_correct {α} [Fintype α] [DecidableEq α] (p : Phase α)
    (degree : degreeLE p 1) (x : α → Bool) : (linearCoefficients p).value x = sign (eval p x) := by
  induction p with
  | nil => simp [linearCoefficients]
  | cons m rest ih =>
    have hm := degree m (List.mem_cons_self ..)
    have small : degreeLE rest 1 := fun t ht => degree t (List.mem_cons_of_mem _ ht)
    change ((linearTerm m).add (linearCoefficients rest)).value x = _
    rw [Affine.value_add, ih small, eval_cons, sign_xor]
    congr 1
    rcases m with _ | ⟨i, _ | ⟨j, tail⟩⟩
    · simp [linearTerm]
    · simp [linearTerm]
    · simp at hm

theorem linear_phase {α : Type*} [Fintype α] [DecidableEq α] (p : Phase α) (degree : degreeLE p 1) :
    ∃ (c : Bool) (a : α → Bool), ∀ x : α → Bool,
      sign (eval p x) = sign c * ∏ i, sign (a i && x i) :=
  ⟨(linearCoefficients p).constant, (linearCoefficients p).coefficient,
    fun x => (linearCoefficients_correct p degree x).symm⟩

end PhysicalPnp.PhaseDerivative
