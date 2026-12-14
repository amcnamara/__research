import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace InteriorClockAcceptance

/-- A projected accepting map with a given contraction estimate and forbidden
    columns cannot see amplitude outside the corresponding input set. -/
theorem accept_support {I J : Type} [Fintype I] [Fintype J] (T : J → I → ℂ)
    (a : I → ℂ) (legal : I → Prop) [DecidablePred legal]
    (zero : ∀ j i, ¬ legal i → T j i = 0)
    (bound : ∀ b : I → ℂ, ∑ j, ‖∑ i, T j i * b i‖ ^ 2 ≤ ∑ i, ‖b i‖ ^ 2) :
    ∑ j, ‖∑ i, T j i * a i‖ ^ 2 ≤ ∑ i, if legal i then ‖a i‖ ^ 2 else 0 := by
  classical
  let b : I → ℂ := fun i => if legal i then a i else 0
  have agree (j : J) : (∑ i, T j i * a i) = ∑ i, T j i * b i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : legal i
    · simp [b, h]
    · simp [b, h, zero j i h]
  have mass : (∑ i, ‖b i‖ ^ 2) = ∑ i, if legal i then ‖a i‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : legal i <;> simp [b, h]
  simp_rw [agree]
  exact (bound b).trans_eq mass

private def change (a b : Bool) : ℕ := if a = b then 0 else 1

/-- In one link the primary values agree, leaving exactly two auxiliary
    choices when the common bit is zero. -/
theorem link_choices (a : Bool) :
    ((Finset.univ : Finset (Bool × Bool)).filter
       (fun z => a.toNat + z.1.toNat + z.2.toNat = 1)).card =
      if a then 1 else 2 := by cases a <;> decide

/-- Each changed port value costs one extra auxiliary bit per color.
    The canonical pair (!a,false) attains the lower bound. -/
theorem link_cost (a b s t : Bool) (hit : b.toNat + s.toNat + t.toNat = 1) :
    change a b ≤ change (!a) s + change false t ∧
      change a b = change (!a) (!b) + change false false := by
  revert a b s t
  decide

/-- Three private equations leave a uniform singleton-fault block.
    The four unnormalised Walsh row sums are (4,0,0,0). -/
theorem block_sums (u v : Bool) :
    (1 : ℤ) + (if u then -1 else 1) + (if v then -1 else 1) +
      (if u == v then 1 else -1) = if u || v then 0 else 4 := by
  cases u <;> cases v <;> decide

/-- Give each gate one of the two occurrences in each adjacent complementary
    prefix pair. Its three auxiliary bits occur twice, twice and once. -/
theorem gate_cost (a b a' b' : Bool) :
    3 * change b b' ≤
      2 * change (!a && b) (!a' && b') + 2 * change (a && b) (a' && b') +
        change (a && !b) (a' && !b') + change a a' + change (a || b) (a' || b') := by
  revert a b a' b'
  decide

#print axioms accept_support
#print axioms link_choices
#print axioms link_cost
#print axioms block_sums
#print axioms gate_cost

end InteriorClockAcceptance
