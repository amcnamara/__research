import Init

/- Multilinear Boolean polynomials as functions on the entire cube.
   Degree is spanned by variable products of bounded length.
   The calculus checks the actual product after Boolean simplification. -/
namespace BinaryPinSubstitution

variable {I J : Type}

abbrev Poly (I : Type) := (I → Bool) → Bool
def con (b : Bool) : Poly I := fun _ => b
def add (p q : Poly I) : Poly I := fun x => xor (p x) (q x)
def mul (i : I) (p : Poly I) : Poly I := fun x => x i && p x
def nmul (i : I) (p : Poly I) : Poly I := fun x => !(x i) && p x

theorem complement (i : I) (p : Poly I) : add p (mul i p) = nmul i p := by
  funext x
  unfold add mul nmul
  cases x i <;> cases p x <;> rfl

theorem restore (i : I) (p : Poly I) : add p (nmul i p) = mul i p := by
  funext x
  unfold add mul nmul
  cases x i <;> cases p x <;> rfl

inductive Low : Nat → Poly I → Prop
  | const (d : Nat) (b : Bool) : Low d (con b)
  | up {d p} : Low d p → Low (d+1) p
  | step {d p} (i : I) : Low d p → Low (d+1) (mul i p)
  | sum {d p q} : Low d p → Low d q → Low d (add p q)

inductive PC (A : Poly I → Prop) (d : Nat) : Poly I → Prop
  | zero : PC A d (con false)
  | input {p} : A p → Low d p → PC A d p
  | sum {p q} : PC A d p → PC A d q → PC A d (add p q)
  | step {p} (i : I) : PC A d p → Low d (mul i p) → PC A d (mul i p)

variable {A : Poly I → Prop} {d : Nat} {p : Poly I}

theorem low (hp : PC A d p) : Low d p := by
  induction hp with
  | zero => exact .const _ _
  | input _ h => exact h
  | sum _ _ h k => exact .sum h k
  | step _ _ h _ => exact h

/-- Even when the parent already has degree d, its complemented product
    costs no extra degree if the requested output also has degree at most d. -/
theorem negStep (i : I) (hp : PC A d p) (hq : Low d (nmul i p)) :
    PC A d (nmul i p) := by
  have ht := Low.sum (low hp) hq
  rw [restore] at ht
  rw [← complement]
  exact .sum hp (.step i hp ht)

inductive Image (J : Type)
  | fixed (b : Bool)
  | pos (j : J)
  | neg (j : J)

def ev : Image J → Poly J
  | .fixed b => con b
  | .pos j => fun x => x j
  | .neg j => fun x => !(x j)

def sub (σ : I → Image J) (f : Poly I) : Poly J := fun x => f (fun i => ev (σ i) x)

def times : Image J → Poly J → Poly J
  | .fixed false, _ => con false
  | .fixed true, p => p
  | .pos j, p => mul j p
  | .neg j, p => nmul j p

theorem subMul (σ : I → Image J) (i : I) (p : Poly I) :
    sub σ (mul i p) = times (σ i) (sub σ p) := by
  funext x
  change (ev (σ i) x && sub σ p x) = times (σ i) (sub σ p) x
  cases σ i with
  | fixed b => cases b <;> cases e : sub σ p x <;> simp [ev, con, times, e]
  | pos => rfl
  | neg => rfl

theorem imageLow (σ : I → Image J) (h : Low d p) : Low d (sub σ p) := by
  induction h with
  | const => exact .const _ _
  | up _ ih => exact .up ih
  | sum _ _ ih ik => exact .sum ih ik
  | step i _ ih =>
    rw [subMul]
    cases σ i with
    | fixed b =>
      cases b
      · exact .const _ _
      · exact .up ih
    | pos j => exact .step j ih
    | neg j =>
      change Low _ (nmul j _)
      rw [← complement]
      exact .sum (.up ih) (.step j ih)

/-- A proof of a false pin can be transported through any literal projection.
    Each available axiom must receive its own proof at the stated budget. -/
theorem transfer (σ : I → Image J) {B : Poly J → Prop}
    (axioms : ∀ f, A f → Low d f → PC B d (sub σ f)) (proof : PC A d p) :
    PC B d (sub σ p) := by
  induction proof with
  | zero => exact .zero
  | input h k => exact axioms _ h k
  | sum _ _ ih ik => exact .sum ih ik
  | step i _ k ih =>
    have hk := imageLow σ k
    rw [subMul] at hk ⊢
    revert hk
    cases σ i with
    | fixed b =>
      cases b
      · exact fun _ => .zero
      · exact fun _ => ih
    | pos j => exact fun hk => .step j ih hk
    | neg j => exact negStep j ih

end BinaryPinSubstitution

#print axioms BinaryPinSubstitution.low
#print axioms BinaryPinSubstitution.negStep
#print axioms BinaryPinSubstitution.imageLow
#print axioms BinaryPinSubstitution.transfer
