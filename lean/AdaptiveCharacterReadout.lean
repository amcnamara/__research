import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AdaptiveCharacterReadout

/-- The observable P is read at every terminal. The legs include all
outcomes and any residual work, with dimension allowed to depend on i. -/
inductive Total : {X : Type} → [Fintype X] → [DecidableEq X] →
    Matrix X X ℂ → Matrix X X ℂ → Prop
  | stop {X : Type} [Fintype X] [DecidableEq X] (P : Matrix X X ℂ) : Total P P
  | branch {X I : Type} [Fintype I] [Fintype X] [DecidableEq X]
      {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
      (P : Matrix X X ℂ) (K : (i : I) → Matrix (Y i) X ℂ)
      (Q A : (i : I) → Matrix (Y i) (Y i) ℂ)
      (complete : ∑ i, (K i).conjTranspose * K i = 1)
      (keep : ∀ i, Q i * K i = K i * P)
      (child : ∀ i, Total (Q i) (A i)) :
      Total P (∑ i, (K i).conjTranspose * (A i * K i))

theorem conserve {X : Type} [Fintype X] [DecidableEq X]
    {P A : Matrix X X ℂ} (h : Total P A) : A = P := by
  induction h with
  | stop => rfl
  | branch P K Q A complete keep _ ih =>
    simp_rw [ih, keep, ← Matrix.mul_assoc]
    rw [← Finset.sum_mul, complete, one_mul]

#print axioms conserve

end AdaptiveCharacterReadout
