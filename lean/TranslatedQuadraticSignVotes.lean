import FiniteAffineProjectionFourier

/-! The four translated probes of a binary quadratic phase, with adversarial table errors. -/
namespace TranslatedQuadraticSignVotes
open ShortParity AffineProjection

inductive Term (n : Nat)
  | one
  | linear (i : Fin n)
  | pair (i j : Fin n)

def value : Term n → Mask n → Bool
  | .one, _ => true
  | .linear i, x => x i
  | .pair i j, x => x i && x j

def polar : Term n → Mask n → Mask n → Bool
  | .pair i j, h, k => (h i && k j) ^^ (k i && h j)
  | _, _, _ => false

def square (f : Mask n → Bool) (x h k : Mask n) : Bool :=
  ((f x ^^ f (sx x h)) ^^ f (sx x k)) ^^ f (sx x (sx h k))

def quadratic (terms : List (Term n)) (x : Mask n) : Bool :=
  terms.foldr (fun t old => value t x ^^ old) false

def polarValue (terms : List (Term n)) (h k : Mask n) : Bool :=
  terms.foldr (fun t old => polar t h k ^^ old) false

private theorem square_xor (f g : Mask n → Bool) (x h k : Mask n) :
    square (fun y => f y ^^ g y) x h k = (square f x h k ^^ square g x h k) := by
  simp only [square, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

private theorem polar_term (t : Term n) (x h k : Mask n) : square (value t) x h k = polar t h k := by
  cases t with
  | one => rfl
  | linear i =>
    simp only [square, value, polar, sx]
    cases x i <;> cases h i <;> cases k i <;> rfl
  | pair i j =>
    simp only [square, value, polar, sx]
    cases x i <;> cases x j <;> cases h i <;> cases h j <;> cases k i <;> cases k j <;> rfl

/-- A translated square recovers the same polar value at every origin. -/
theorem translated_square (terms : List (Term n)) (x h k : Mask n) :
    square (quadratic terms) x h k = polarValue terms h k := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    change square (fun y => value t y ^^ quadratic ts y) x h k =
      (polar t h k ^^ polarValue ts h k)
    rw [square_xor, polar_term, ih]

def miss (a b : Bool) : Int := if a = b then 0 else 1

private theorem miss_xor (a b c d : Bool) :
    miss (a ^^ b) (c ^^ d) ≤ miss a c + miss b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem cube_mono (f g : Mask n → Int) (h : ∀ x, f x ≤ g x) : cube f ≤ cube g := by
  have nonneg := cube_nonneg (fun x => g x - f x) (fun x => by
    change 0 ≤ g x - f x
    have hx := h x
    omega)
  have sum := cube_add f (fun x => g x - f x)
  have eq : (fun x => f x + (g x - f x)) = g := by funext x; omega
  rw [eq] at sum
  omega

/-- Repetitions of an address are legal. The count of wrong four-probe ballots is bounded
by four times the total Hamming corruption of the received table. -/
theorem damaged_square_count (terms : List (Term n)) (received : Mask n → Bool) (h k : Mask n) :
    cube (fun x => miss (square received x h k) (polarValue terms h k)) ≤
      4 * cube (fun x => miss (received x) (quadratic terms x)) := by
  let err := fun x => miss (received x) (quadratic terms x)
  have point (x : Mask n) : miss (square received x h k) (polarValue terms h k) ≤
      ((err x + err (sx x h)) + err (sx x k)) + err (sx x (sx h k)) := by
    rw [← translated_square terms x h k]
    unfold square
    exact Int.le_trans (miss_xor _ _ _ _) (Int.add_le_add_right
      (Int.le_trans (miss_xor _ _ _ _) (Int.add_le_add_right (miss_xor _ _ _ _) _)) _)
  have total := cube_mono _ _ point
  simp only [cube_add, cube_shift] at total
  change _ ≤ 4 * cube err
  omega

/-- Fewer than one eighth damaged signs guarantee a strict majority for every polar bit. -/
theorem strict_majority (terms : List (Term n)) (received : Mask n → Bool) (h k : Mask n)
    (few : 8 * cube (fun x => miss (received x) (quadratic terms x)) < cube (fun _ : Mask n => 1)) :
    2 * cube (fun x => miss (square received x h k) (polarValue terms h k)) <
      cube (fun _ : Mask n => 1) := by
  have bound := damaged_square_count terms received h k
  omega

#print axioms translated_square
#print axioms damaged_square_count
#print axioms strict_majority
end TranslatedQuadraticSignVotes
