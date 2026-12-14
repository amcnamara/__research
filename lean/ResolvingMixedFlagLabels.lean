/-!
Two steps in the public search. Forms and polar values are given by their
evaluation maps. The last step accepts an arbitrary representative of a label,
including one which fails the equations.
-/
namespace ResolvingMixedFlagLabels

variable {D : Type}

def wedge (w p : D → Bool) (d t : D) : Bool :=
  xor (w d && p t) (p d && w t)

/-- Contracting every old polar into P forces the old part w back into P. -/
theorem oldPart (P : (D → Bool) → Prop) (S : (D → D → Bool) → Prop)
    (add : ∀ a b, P a → P b → P (fun t => xor (a t) (b t)))
    (w p : D → Bool) (d : D) (hp : P p) (one : p d = true)
    (contract : ∀ B, S B → P (B d)) (old : S (wedge w p)) : P w := by
  have c := contract _ old
  cases e : w d with
  | false =>
    have u : wedge w p d = w := by
      funext t
      simp [wedge, e, one]
    exact u ▸ c
  | true =>
    have u : (fun t => xor (wedge w p d t) (p t)) = w := by
      funext t
      simp [wedge, e, one]
      cases p t <;> cases w t <;> rfl
    exact u ▸ add _ _ c hp

/-- The contraction at a direction seen by z has all values of P
up to their unique correction by z. A second contraction detected by
one such value contributes a form nonzero on the first direction. -/
theorem secondDirection (z p : D → Bool) (v u : D)
    (one : z v = true) (sees : xor (p u) (p v && z u) = true) :
    wedge z p v v = false ∧ wedge z p u v = true := by
  unfold wedge
  rw [one]
  revert sees
  cases p v <;> cases p u <;> cases z u <;> decide

/-- In the binary case, the mixed difference vanishes on the kernel of Q.
This is precisely the contraction test on the proposed direction. -/
theorem sameDifference {X L : Type} (f : X → Bool) (Q : X → L)
    (shift : X → X) (a : X)
    (polar : ∀ x, Q x = Q a →
      xor (xor (f (shift x)) (f x)) (xor (f (shift a)) (f a)) = false)
    (x : X) (layer : Q x = Q a) (passes : f (shift a) = f a) :
    f (shift x) = f x := by
  have h := polar x layer
  rw [passes] at h
  revert h
  cases f (shift x) <;> cases f x <;> cases f a <;> decide

/-- Equations can be vector-valued. The implication needs no proof that the
anchor is itself a solution. -/
theorem shiftAtLabel {X L E : Type} (F : X → E) (zero : E) (Q : X → L)
    (g : X → Bool) (shift : X → X) (a : X)
    (pin : ∀ x, F x = zero → g x = true → Q x = Q a)
    (flip : ∀ x, g (shift x) = !g x)
    (constant : ∀ x, Q x = Q a → F (shift a) = F a → F (shift x) = F x)
    (trial : F (shift a) = F a)
    {x : X} (hx : F x = zero) :
    let y := if g x then shift x else x
    F y = zero ∧ g y = false := by
  cases e : g x with
  | false => exact ⟨hx,e⟩
  | true =>
    have same := constant x (pin x hx e) trial
    exact ⟨same.trans hx, (flip x).trans (by rw [e]; rfl)⟩

#print axioms oldPart
#print axioms secondDirection
#print axioms sameDifference
#print axioms shiftAtLabel
end ResolvingMixedFlagLabels
