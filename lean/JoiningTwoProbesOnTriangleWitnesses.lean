import QuadraticGuardSubstitution

namespace JoiningTwoProbesOnTriangleWitnesses

open BinaryPinSubstitution DoubleGuardReadout

variable {I J : Type} {A : Poly I → Prop} {d r : Nat} {p g : Poly I}

def plusPin (A : Poly I → Prop) (g : Poly I) (b : Bool) (f : Poly I) : Prop :=
  A f ∨ f = add g (con b)

def side (g : Poly I) (b : Bool) : Poly I := add g (con (!b))

theorem under (h : Low r g) (b : Bool) (branch : PC (plusPin A g b) d p) :
    PC A (d+r) (prod (side g b) p) := by
  have hx : Low r (side g b) := .sum h (.const _ _)
  induction branch with
  | zero =>
    rw [show prod (side g b) (con false) = con false by
      funext z; simp [prod,con]]
    exact .zero
  | @input q a l =>
    rcases a with ha | rfl
    · exact multiply (.input ha (weaken l (Nat.le_add_right _ _))) l hx (Nat.le_refl _)
    · rw [show prod (side g b) (add g (con b)) = con false by
        funext z; dsimp [side,prod,add,con]; cases b <;> cases g z <;> rfl]
      exact .zero
  | @sum q s _ _ u v =>
    rw [show prod (side g b) (add q s) =
        add (prod (side g b) q) (prod (side g b) s) by
      funext z; dsimp [prod,add]; cases side g b z <;> cases q z <;> cases s z <;> rfl]
    exact .sum u v
  | @step q i _ l u =>
    have eq : prod (side g b) (mul i q) = mul i (prod (side g b) q) := by
      funext z; dsimp [prod,mul]; cases z i <;> cases side g b z <;> rfl
    rw [eq]
    exact .step i u (eq ▸ bound l hx)

theorem both (h : Low r g) (branches : ∀ b, PC (plusPin A g b) d p) :
    PC A (d+r) p := by
  have eq : add (prod (side g false) p) (prod (side g true) p) = p := by
    funext z; dsimp [prod,side,add,con]; cases p z <;> cases g z <;> rfl
  exact eq ▸ PC.sum (under h false (branches false)) (under h true (branches true))

theorem transfer {B : Poly J → Prop} {D : Nat}
    (σ : I → Poly J) (small : ∀ i, Low 6 (σ i))
    (budget : (d+r)*6+6 ≤ D)
    (given : ∀ f, A f → Low (d+r) f → PC B D (QuadraticGuardSubstitution.subst σ f))
    (h : Low r g) (branches : ∀ b, PC (plusPin A g b) d p) :
    PC B D (QuadraticGuardSubstitution.subst σ p) :=
  QuadraticGuardSubstitution.transport σ small budget given (both h branches)

theorem jointPinBudget (P t H d w a k : Nat)
    (pos : 2 ≤ P) (test : 4096*P*t ≤ H)
    (tau : 1 ≤ t) (dmax : d ≤ t)
    (wmax : w ≤ t) (amax : a ≤ t) (kmax : k ≤ t) :
    18*(a+w) + 3*(256*P*t+1) ≤ H ∧
    18*(a+w + max k (d+1)) ≤ H ∧
    8*(P-1)*6*t ≤ 256*P*t := by
  have lo := Nat.mul_le_mul_right t pos
  have mi := Nat.mul_le_mul_right t (Nat.sub_le P 1)
  rw [Nat.mul_assoc] at test
  rw [Nat.mul_assoc 256, Nat.mul_assoc 8, Nat.mul_assoc 8,
    Nat.mul_assoc (P-1) 6 t, Nat.mul_left_comm (P-1) 6]
  omega

#print axioms under
#print axioms both
#print axioms transfer
#print axioms jointPinBudget
end JoiningTwoProbesOnTriangleWitnesses
