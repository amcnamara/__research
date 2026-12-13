import Mathlib.Tactic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic

namespace GuardedAffineProjection
open Module
abbrev F := ZMod 2
variable {ι : Type} [DecidableEq ι]

/-- Positions of zeroes in the inactive clique, including the empty choice. -/
def symbol : Option ι → ι → F
  | none => 0
  | some i => Pi.single i 1

theorem alphabet : AffineIndependent F (@symbol ι _) := by
  rw [affineIndependent_iff_linearIndependent_vsub F _ none]
  let pick : {i : Option ι // i ≠ none} → ι :=
    fun | ⟨none,h⟩ => (h rfl).elim
        | ⟨some i,_⟩ => i
  have inj : Function.Injective pick := by
    rintro ⟨(_|a),ha⟩ ⟨(_|b),hb⟩ h <;> first | contradiction | simpa [pick] using h
  have eq : (fun p : {i : Option ι // i ≠ none} => symbol p.val -ᵥ symbol none) =
      ((fun i : ι => (Pi.single i 1 : ι → F)) ∘ pick) := by
    funext p
    rcases p with ⟨(_|v),hv⟩ <;> first | contradiction | simp [symbol,pick,vsub_eq_sub]
  rw [eq]
  exact (Pi.linearIndependent_single_one ι F).comp pick inj

theorem local_cost (k : ℕ) : 4*(k+1)^2 ≤ 9*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _|_|k
    · decide
    · decide
    · rw [pow_succ 2 (k+1+1)]
      have norm : 4*(k+1+1+1+1)^2+4*(k^2+4*k+2) =
          2*(4*(k+1+1+1)^2) := by ring
      omega

/-- For any finite collection of different visible symbols inside a
    k-dimensional affine span, bound the squared overlap numerator. -/
theorem visible [Fintype ι] {β : Type} [Fintype β]
    (s : Set (ι → F)) (idx : β ↪ Option ι) (inside : ∀ i, symbol (idx i) ∈ s) :
    4*(Fintype.card β)^2 ≤ 9*2^(finrank F (vectorSpan F s)) := by
  have sub : Set.range (symbol ∘ idx) ⊆ s := by
    rintro z ⟨i,rfl⟩
    exact inside i
  have le := Submodule.finrank_mono (vectorSpan_mono F sub)
  generalize hc : Fintype.card β = n
  cases n with
  | zero => simp
  | succ k =>
    rw [(alphabet.comp_embedding idx).finrank_vectorSpan hc] at le
    exact (local_cost k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))

#print axioms alphabet
#print axioms local_cost
#print axioms visible
end GuardedAffineProjection
