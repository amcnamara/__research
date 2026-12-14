import DoubleGuardReadout

/- Boolean dynamic polynomial calculus. A fresh multiplication pays for
   the image of its actual parent, never for the previous proof cap again.
   The input certificates are an explicit hypothesis. -/
namespace QuadraticGuardSubstitution

open BinaryPinSubstitution DoubleGuardReadout

variable {I J : Type} {d r D : Nat}
variable {A : Poly I → Prop} {B : Poly J → Prop} {p : Poly I}

def subst (σ : I → Poly J) (f : Poly I) : Poly J :=
  fun x => f (fun i => σ i x)

theorem image (σ : I → Poly J) (hσ : ∀ i, Low r (σ i))
    (h : Low d p) : Low (d*r) (subst σ p) := by
  induction h with
  | const => exact .const _ _
  | up _ ih => rw [Nat.succ_mul]; exact weaken ih (Nat.le_add_right _ _)
  | step i _ ih =>
    rw [Nat.succ_mul]
    exact bound ih (hσ i)
  | sum _ _ ih ik => exact .sum ih ik

theorem transport (σ : I → Poly J) (hσ : ∀ i, Low r (σ i))
    (budget : d*r + r ≤ D)
    (given : ∀ f, A f → Low d f → PC B D (subst σ f))
    (proof : PC A d p) : PC B D (subst σ p) := by
  induction proof with
  | zero => exact .zero
  | input h l => exact given _ h l
  | sum _ _ ih ik => exact .sum ih ik
  | step i prev _ ih =>
    exact multiply ih (image σ hσ (low prev)) (hσ i) budget

theorem quadratic (σ : I → Poly J) (hσ : ∀ i, Low 2 (σ i))
    (given : ∀ f, A f → Low d f → PC B (max 6 (2*d+2)) (subst σ f))
    (proof : PC A d p) : PC B (max 6 (2*d+2)) (subst σ p) :=
  transport σ hσ (by omega) given proof

/-- A forbidden corner for a parity gate needs two more factors after
    the gate equation has been derived. The three arguments are the
    indicators of agreement with that forbidden corner. -/
theorem corner (f g h : Poly J)
    (hf : Low 2 f) (hg : Low 2 g)
    (gate : PC B D (add (add f g) h)) (hh : Low 2 h) (cap : 6 ≤ D) :
    PC B D (prod f (prod g h)) := by
  have l : Low 2 (add (add f g) h) := .sum (.sum hf hg) hh
  have s := multiply gate l hg (by omega)
  have t := multiply s (bound l hg) hf cap
  have e : prod f (prod g (add (add f g) h)) = prod f (prod g h) := by
    funext x
    dsimp only [prod, add]
    cases f x <;> cases g x <;> cases h x <;> rfl
  rw [e] at t
  exact t

#print axioms image
#print axioms transport
#print axioms quadratic
#print axioms corner
end QuadraticGuardSubstitution
