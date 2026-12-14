import Std

/- Binary column images used to acquire one linear form. Mixing the basis
   matters because the squaring expression is quadratic, not additive. -/
namespace SwappedLadderPreservers
variable {ι : Type}
abbrev Vec (ι : Type) := ι → Bool
abbrev Op (ι : Type) := Vec ι → Vec ι

def plus (v w : Vec ι) : Vec ι := fun i => v i ^^ w i
def sumOp (A B : Op ι) : Op ι := fun x => plus (A x) (B x)
def Additive (A : Op ι) := ∀ x y, A (plus x y) = plus (A x) (A y)
def sq (D : Op ι) (x : Vec ι) := plus (D (D x)) (D x)
def bracket (A B : Op ι) (x : Vec ι) := plus (A (B x)) (B (A x))

theorem polar (A B : Op ι) (a : Additive A) (b : Additive B)
    (x : Vec ι) (i : ι) :
    sq (sumOp A B) x i = (sq A x i ^^ sq B x i ^^ bracket A B x i) := by
  unfold sq sumOp bracket
  rw [a, b]
  simp only [plus]
  cases A (A x) i <;> cases A (B x) i <;> cases B (A x) i <;>
    cases B (B x) i <;> cases A x i <;> cases B x i <;> rfl

theorem square_zero (N : Op ι) (h : Additive N)
    (zero : ∀ x i, N (N x) i = false) (x : Vec ι) (i : ι) :
    sq N x i = N x i ∧ sq (sumOp id N) x i = N x i := by
  unfold sq sumOp
  simp only [id]
  rw [h]
  simp only [plus,zero]
  cases x i <;> cases N x i <;> decide

/- Residues modulo the top edges and the even z-column at a,c.
   u,v,w are z-coefficients at a,b,c. p,q are shears of b to a,c.
   alpha,beta,gamma are the diagonal coefficients at z, the cycle, b. -/
def residues (u v w p q alpha beta gamma : Bool) : Prop :=
  u = q ∧ v = q ∧ w = p ∧ v = p ∧ alpha = gamma ∧
    (w ^^ alpha ^^ beta ^^ p) = (u ^^ q)

theorem swapped (u v w p q alpha beta gamma : Bool) :
    residues u v w p q alpha beta gamma ↔
      u = v ∧ w = v ∧ p = v ∧ q = v ∧ alpha = beta ∧ gamma = beta := by
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,e⟩
    cases v <;> cases alpha <;> cases beta <;> first | contradiction | decide
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    unfold residues
    cases q <;> cases gamma <;> decide

#print axioms polar
#print axioms square_zero
#print axioms swapped
end SwappedLadderPreservers
