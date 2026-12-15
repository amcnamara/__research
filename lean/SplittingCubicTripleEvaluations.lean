import Std

namespace SplittingCubicTripleEvaluations

variable {I J : Type} (low mul : J → I)

def slice (b : Bool) (w : I → Bool) : Prop :=
  ∀ j, w (mul j) = (b && w (low j))

theorem evaluation (x : Bool) (w : I → Bool)
    (product : ∀ j, w (mul j) = (w (low j) && x)) :
    slice low mul x w := by
  intro j
  rw [product j, Bool.and_comm]

/-- In each parent space the sum of two children determines both of them.
    In particular the two child dimensions together cannot exceed the parent. -/
theorem recoverChildren (S : (I → Bool) → Prop)
    (separate : ∀ a b, S a → S b → (∀ j, a (low j) = b (low j)) → a = b)
    (u v u' v' : I → Bool) (hv : S v) (hv' : S v')
    (a : slice low mul false u) (b : slice low mul true v)
    (c : slice low mul false u') (d : slice low mul true v')
    (same : ∀ i, (u i ^^ v i) = (u' i ^^ v' i)) :
    u = u' ∧ v = v' := by
  have key : v = v' := by
    apply separate v v' hv hv'
    intro j
    have h := same (mul j)
    rw [a j, b j, c j, d j] at h
    simpa using h
  refine ⟨?_, key⟩
  funext i
  have h := same i
  rw [key] at h
  cases h₀ : u i <;> cases h₁ : u' i <;> cases h₂ : v' i <;>
    simp_all

theorem triple (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat = 1) ↔
      (a ^^ b ^^ c) = true ∧ (a && b) = false ∧
      (a && c) = false ∧ (b && c) = false := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms evaluation
#print axioms recoverChildren
#print axioms triple

end SplittingCubicTripleEvaluations
