import PhysicalPnp.TripleCorrelation
import PhysicalPnp.PhaseLeafCount
import PhysicalPnp.PhaseSplitBounds

/-! Adaptive affine tests and quadratic outputs for the explicit disjoint-triple family. -/

namespace PhysicalPnp.TripleTrees

open CubicEncoding PhaseLeafCount TripleCorrelation
open PhaseSplitBounds (triples)

abbrev Bounded (m d : ℕ) := {p : Phase (Fin m × Fin 3) // degreeLE p d}
abbrev DecisionTree (m : ℕ) := Tree (Bounded m 1) (Bounded m 2)

def read {m d} (p : Bounded m d) : Cube m → Bool := eval p.val

private theorem closed (m : ℕ) : Closed (read (m := m) (d := 1)) (read (d := 2)) := by
  intro q a
  refine ⟨⟨q.val ++ a.val,fun term ht => ?_⟩, fun x => eval_append _ _ x⟩
  rcases List.mem_append.mp ht with h | h
  · exact q.property term h
  · exact (a.property term h).trans (by decide)

/-- Uniform quadratic signals have normalized overlap at most (3/4)^m with
the product of m three-bit controlled-sign signals. -/
theorem score_bound {m} (q : Bounded m 2) : |correlation (eval (triples m)) (read q)| ≤ 6^m := by
  unfold correlation onSet
  simp_rw [sign_xor, PhaseSplitBounds.triples_sign]
  exact quadratic_correlation q.val q.property

theorem assignments (m : ℕ) : (Fintype.card (Cube m) : ℤ) = 8^m := by
  simp [Cube, pow_mul, Nat.mul_comm m 3]

/-- The lower bound counts only leaves reached by some assignment. The affine tests
and the quadratic outputs can mix bits from different triples. -/
theorem reached_leaves {m} (t : DecisionTree m)
    (correct : ∀ x, t.eval read read x = eval (triples m) x) :
    (8:ℤ)^m ≤ (t.reached read Finset.univ : ℤ) * 6^m := by
  simpa only [assignments] using exact_reached_bound read read (closed m) (eval (triples m)) _
    score_bound t correct

theorem approximate_leaves {m} (t : DecisionTree m) :
    (8:ℤ)^m ≤ (t.reached read Finset.univ : ℤ) * 6^m +
      2 * mistakes Finset.univ (eval (triples m)) (t.eval read read) := by
  simpa only [assignments] using error_leaf_tradeoff read read (closed m) (eval (triples m)) _
    score_bound t

/-- With one third error on uniform inputs the exponential base survives. -/
theorem third_error {m} (t : DecisionTree m)
    (accurate : 3 * (mistakes Finset.univ (eval (triples m)) (t.eval read read) : ℤ) ≤ (8:ℤ)^m) :
    (8:ℤ)^m ≤ 3 * ((t.reached read Finset.univ : ℤ)*6^m) := by
  have budget := approximate_leaves t
  omega

/-- Covers can overlap and need not arise from a single tree. -/
theorem cover_size {m} {I : Type*} [Fintype I]
    (regions : I → List (Bounded m 1 × Bool)) (outputs : I → Bounded m 2)
    (covers : ∀ x, ∃ i, x ∈ cell read (regions i) Finset.univ)
    (localExact : ∀ i, ∀ x ∈ cell read (regions i) Finset.univ, read (outputs i) x = eval (triples m) x) :
    (8:ℤ)^m ≤ (Fintype.card I : ℤ) * 6^m := by
  simpa only [assignments] using cover_bound read read (closed m) (eval (triples m)) _
    score_bound regions outputs covers localExact

end PhysicalPnp.TripleTrees
