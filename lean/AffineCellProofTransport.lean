import QuadraticGuardSubstitution

/- A global Boolean PC line can be reused after weighting by the same
   cell at every step. The old system pays once for the cell, even
   if the current proof has already used the whole degree allowance. -/
namespace AffineCellProofTransport
open BinaryPinSubstitution DoubleGuardReadout QuadraticGuardSubstitution

variable {I J : Type} {d t : Nat}
variable {A : Poly I → Prop} {B : Poly J → Prop} {p : Poly I}

structure Cell (A : Poly I → Prop) (B : Poly J → Prop) (t : Nat) where
  σ : I → Poly J
  linear : ∀ i, Low 1 (σ i)
  w : Poly J
  weight : Low t w
  input : ∀ f, A f → B (subst σ f) ∨ prod w (subst σ f) = con false

theorem weighted (c : Cell A B t) (proof : PC A d p) :
    PC B (d+t+1) (prod c.w (subst c.σ p)) := by
  have lin : ∀ {f}, Low d f → Low d (subst c.σ f) := by
    intro f hf
    simpa using image c.σ c.linear hf
  induction proof with
  | zero =>
    rw [show prod c.w (subst c.σ (con false)) = con false from by
      funext x; exact Bool.and_false _]
    exact .zero
  | input h l =>
    rcases c.input _ h with hb | hz
    · exact multiply (.input hb (weaken (lin l) (by omega))) (lin l) c.weight (by omega)
    · rw [hz]
      exact .zero
  | @sum f g _ _ ih ik =>
    rw [show prod c.w (subst c.σ (add f g)) =
        add (prod c.w (subst c.σ f)) (prod c.w (subst c.σ g)) by
      funext x
      dsimp only [prod, subst, add]
      cases c.w x <;> rfl]
    exact .sum ih ik
  | @step f i prev _ ih =>
    rw [show prod c.w (subst c.σ (mul i f)) =
        prod (c.σ i) (prod c.w (subst c.σ f)) by
      funext x
      dsimp only [prod, subst, mul]
      cases c.w x <;> cases c.σ i x <;> rfl]
    exact multiply ih (bound (lin (low prev)) c.weight) (c.linear i) (Nat.le_refl _)

def sumWeights : List (Cell A B t) → Poly J
  | [] => con false
  | c :: rest => add c.w (sumWeights rest)

theorem combine (cs : List (Cell A B t)) (g : Poly J) (proof : PC A d p)
    (target : ∀ c ∈ cs, prod c.w (subst c.σ p) = prod c.w g) :
    PC B (d+t+1) (prod (sumWeights cs) g) := by
  induction cs with
  | nil => exact .zero
  | cons c rest ih =>
    rw [sumWeights, show prod (add c.w (sumWeights rest)) g =
        add (prod c.w g) (prod (sumWeights rest) g) by
      funext x
      dsimp only [prod, add]
      cases c.w x <;> cases sumWeights rest x <;> cases g x <;> rfl]
    rw [← target c (by simp)]
    exact .sum (weighted c proof) (ih (fun a ha => target a (by simp [ha])))

theorem glue (cs : List (Cell A B t)) (g : Poly J) (proof : PC A d p)
    (target : ∀ c ∈ cs, prod c.w (subst c.σ p) = prod c.w g)
    (partition : sumWeights cs = con true) : PC B (d+t+1) g := by
  have h := combine cs g proof target
  rw [partition] at h
  exact h

#print axioms weighted
#print axioms glue
end AffineCellProofTransport
