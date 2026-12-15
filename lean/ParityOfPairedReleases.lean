import ReturningEarlierEquations

/- A binary report after one ternary sum test. Group disjoint triples
of available guard positions. The lower bound uses every subset of the
triples and applies to nonsymmetric reports as well. -/
namespace ParityOfPairedReleases
open MvPolynomial Finset ReturningEarlierEquations

abbrev B := ZMod 2

theorem triples {α : Type} [DecidableEq α] [Fintype α]
    (p : MvPolynomial (α × Fin 3) B)
    (cost : p.totalDegree < Fintype.card α)
    (zero : ∀ v : α × Fin 3 → B, v ≠ 0 →
        (∑ i, if v i = 0 then 0 else (1 : ZMod 3)) = 0 →
        eval v p = 0) : eval (0 : α × Fin 3 → B) p = 0 := by
  let f : α × Fin 3 → α := Prod.fst
  have hp : eval (0 : α → B) (rename f p) = 0 := by
    apply atOrigin _ ((totalDegree_rename_le f p).trans_lt cost)
    intro t ht
    rw [eval_rename]
    apply zero
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
      intro bad
      have h := congrFun bad (i,0)
      simp [onSet, hi, f] at h
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ t <;> simp [onSet, hi, f]
    decide
  rw [eval_rename] at hp
  exact hp

theorem four : ∀ k : Fin 9,
    (k.val % 3 = 0 ∧ k.val.choose 2 % 2 = 0) ↔ k.val = 0 := by decide

#print axioms triples
#print axioms four
end ParityOfPairedReleases
