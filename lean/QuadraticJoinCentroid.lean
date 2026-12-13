import Std

/-! The two linear tests for hidden direct factors of a binary quadratic residual. -/
namespace QuadraticJoin

abbrev V (n : Nat) := Fin n → Bool

variable {n m : Nat}

def add (x y : V n) : V n := fun i => x i ^^ y i
def zero (n : Nat) : V n := fun _ => false
def sumMap (A C : V n → V m) : V n → V m := fun x => add (A x) (C x)
def Linear (A : V n → V m) : Prop := ∀ x y, A (add x y) = add (A x) (A y)

theorem swap (a b c d : V n) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  funext i
  simp only [add, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem linZero {f : V n → V m} (h : Linear f) : f (zero n) = zero m := by
  have diag (k : Nat) (x : V k) : add x x = zero k := by
    funext i
    simp [add, zero]
  rw [← diag n (zero n), h, diag]

structure Center (T : V n → V n → V m) (A : V n → V n) (B : V m → V m) : Prop where
  left : ∀ x y, T (A x) y = B (T x y)
  right : ∀ x y, T x (A y) = B (T x y)
  linA : Linear A
  linB : Linear B

variable {T : V n → V n → V m} {A C : V n → V n} {B D : V m → V m}
variable {q : V n → V m}

def defect (q : V n → V m) (A : V n → V n) (B : V m → V m) (x : V n) :=
  add (q (A x)) (B (q x))

/-- For an idempotent centroid pair the mismatch with the full map is linear in x. -/
theorem defectLinear (h : Center T A B) (idem : ∀ z, B (B z) = B z)
    (polar : ∀ x y, q (add x y) = add (add (q x) (q y)) (T x y)) :
    Linear (defect q A B) := by
  intro x y
  unfold defect
  rw [h.linA, polar, polar, h.linB, h.linB, h.left, h.right]
  rw [idem]
  funext i
  simp only [add]
  cases B (T x y) i <;> cases q (A x) i <;> cases q (A y) i <;>
    cases B (q x) i <;> cases B (q y) i <;> rfl

/-- For fixed x the mismatch is additive on the centroid before any splitting. -/
theorem defectAdd (h : Center T A B) (g : Center T C D)
    (polar : ∀ x y, q (add x y) = add (add (q x) (q y)) (T x y))
    (alt : ∀ x, T x x = zero m) (x : V n) :
    defect q (sumMap A C) (sumMap B D) x = add (defect q A B x) (defect q C D x) := by
  unfold defect sumMap
  rw [polar, h.left, g.right, alt, linZero g.linB, linZero h.linB]
  have hz (y : V m) : add y (zero m) = y := by funext i; simp [add, zero]
  rw [hz, swap]

/-- Nondegeneracy makes the input maps commute. -/
theorem commuteInput (h : Center T A B) (g : Center T C D)
    (faithful : ∀ x y, (∀ z, T x z = T y z) → x = y) (x : V n) : A (C x) = C (A x) := by
  apply faithful
  intro z
  rw [h.left, ← h.right, g.left, h.right, g.left, h.left]

/-- Thus the square-equals-self test is linear in the maps. -/
theorem squareAdd (a : Linear A) (c : Linear C)
    (comm : ∀ x, A (C x) = C (A x)) (x : V n) :
    sumMap A C (sumMap A C x) = add (A (A x)) (C (C x)) := by
  unfold sumMap
  rw [a, c, comm]
  funext i
  simp only [add]
  cases C (A x) i <;> cases A (A x) i <;> cases C (C x) i <;> rfl

/-- The two targets include their projected constant terms. -/
theorem splitTarget (h : Center T A B)
    (polar : ∀ x y, q (add x y) = add (add (q x) (q y)) (T x y))
    (alt : ∀ x, T x x = zero m) (eqv : ∀ x, q (A x) = B (q x))
    (x : V n) (c : V m) :
    q x = c ↔ q (A x) = B c ∧ q (add x (A x)) = add c (B c) := by
  have hz (y : V m) : add y (zero m) = y := by funext i; simp [add, zero]
  rw [polar, h.right, alt, linZero h.linB, hz, eqv]
  constructor
  · intro eq
    rw [eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    funext i
    have m := congrFun h2 i
    unfold add at m
    cases a : q x i <;> cases b : c i <;> cases d : B c i <;> simp [a,b,d] at m ⊢

#print axioms defectLinear
#print axioms defectAdd
#print axioms commuteInput
#print axioms squareAdd
#print axioms splitTarget

end QuadraticJoin
