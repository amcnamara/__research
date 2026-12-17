import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
Choosing a shift separately on each raw row and factoring
the cost of a square through the two boundary signs.
-/

namespace BoundaryFactorsOnMeasuredPrefixes
open Finset

variable {U R : Type}

/-- A common choice on each class, indexed here by all its members.
For unused rows the mask is constant. Remove it. -/
theorem recenter (uses : U → R → Prop) (mask : U → R → Bool)
    (same : ∀ r i j, ¬ uses i r → ¬ uses j r → mask i r = mask j r) :
    ∃ corrected : U → R → Bool,
      (∀ r i j, (corrected i r ^^ corrected j r) = (mask i r ^^ mask j r)) ∧
      (∀ i r, ¬ uses i r → corrected i r = false) := by
  classical
  let h (r : R) := ∃ i, ¬ uses i r
  let b (r : R) := if p : h r then mask (Classical.choose p) r else false
  refine ⟨fun i r => mask i r ^^ b r, ?_, ?_⟩
  · intro r i j
    dsimp only
    cases mask i r <;> cases mask j r <;> cases b r <;> rfl
  · intro i r e
    have p : h r := ⟨i,e⟩
    dsimp only [b]
    rw [dif_pos p, same r i _ e (Classical.choose_spec p)]
    simp

/-- After substitution, one sign is needed at a row used once,
at most two when it is used twice or more. -/
theorem cost (q : ℕ) (a : Bool) (unused : q = 0 → a = false) :
    (decide (q % 2 = 1) ^^ a).toNat + a.toNat ≤ q := by
  cases a <;> by_cases e : q % 2 = 1 <;> simp [e, Bool.toNat] at unused ⊢ <;> omega

variable {V : Type} [CommRing V] [Algebra ℝ V]
  {A : Type} [Fintype A] [Fintype U]

/-- Contract a real positive matrix against the external functional.
Each column uses only multipliers from the permitted degree subspace. -/
theorem contract (L : V →ₗ[ℝ] ℝ) (W : Submodule ℝ V)
    (pos : ∀ f ∈ W, 0 ≤ L (f*f))
    (g : A → U → ℝ) (w : U → V) (sub : ∀ u, w u ∈ W) :
    0 ≤ ∑ u, ∑ v, (∑ i, g i u * g i v) * L (w u * w v) := by
  have col (i : A) : (∑ u, g i u • w u) ∈ W :=
    W.sum_mem fun u _ => W.smul_mem _ (sub u)
  have p := Finset.sum_nonneg (s := univ) (fun i _ => pos _ (col i))
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul] at p
  rw [Finset.sum_comm] at p
  simp only [Finset.sum_mul]
  refine le_trans p (le_of_eq ?_)
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring_nf

#print axioms recenter
#print axioms cost
#print axioms contract
end BoundaryFactorsOnMeasuredPrefixes
