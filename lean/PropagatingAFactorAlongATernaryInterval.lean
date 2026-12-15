import TwoFilledColoursOnOnePureRow

namespace TernaryInterval

open MvPolynomial FormalAffinePC TwoFilledColours

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}

private theorem diff {p q : MvPolynomial σ K}
    (a : Der S 3 p) (b : Der S 3 q) : Der S 3 (p-q) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using a.add (b.scale (-1 : K))

private theorem cancel {p : MvPolynomial σ K} {c : K} (hc : c ≠ 0)
    (a : Der S 3 (c • p)) : Der S 3 p := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using a.scale c⁻¹

/-- Transport the factor B, paying for three actual cubic products.
Only the constant c is inverted. -/
theorem follow {B t u v : MvPolynomial σ K} {c : K} (hc : c ≠ 0)
    (hB : Aff B) (ht : Aff (t - c • (1 : MvPolynomial σ K)))
    (hu : Aff u) (hv : Aff v) (hw : Aff (u+t))
    (ann : Der S 3 (B * (t - c • 1))) (mark : Der S 3 (B*u))
    (link : Der S 3 ((u+t)*v)) : Der S 3 (B*v) := by
  have h := link.byAffine (Nat.add_le_add_right (two hw hv) 1) hB
  have a := mark.byAffine (Nat.add_le_add_right (two hB hu) 1) hv
  have b := ann.byAffine (Nat.add_le_add_right (two hB ht) 1) hv
  apply cancel hc
  convert diff (diff h a) b using 1
  rw [mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc]
  ring

/-- The measured short reading gives a sum involving the last jump
twice. A factor killed by t-c is therefore killed outright. -/
theorem erase {B t : MvPolynomial σ K} {c : K}
    (hc : c ≠ 0) (hB : Aff B) (ht : Aff t)
    (ann : Der S 3 (B * (t - c • 1)))
    (u : ℕ → MvPolynomial σ K) (j : ℕ)
    (hu : ∀ i, i ≤ j → Aff (u i))
    (first : Der S 3 (u 0))
    (step : ∀ i, i < j → Der S 3 ((u i+t)*u (i+1)))
    (pin : Der S 3 ((∑ i ∈ Finset.range (j+1), u i) + u j + t)) :
    Der S 3 B := by
  have ht' : Aff (t - c • 1) := Submodule.sub_mem _ ht
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
  have chain (i : ℕ) (hi : i ≤ j) : Der S 3 (B * u i) := by
    induction i with
    | zero =>
      rw [mul_comm]
      exact first.byAffine ((Nat.add_le_add_right (affineDegree (hu 0 hi)) 1).trans
        (by decide)) hB
    | succ i ih =>
      have h := Nat.le_of_succ_le hi
      exact follow hc hB ht' (hu i h) (hu (i+1) hi) (Submodule.add_mem _ (hu i h) ht)
        ann (ih h) (step i hi)
  have partialSum (k : ℕ) (hk : k ≤ j+1) :
      Aff (∑ i ∈ Finset.range k, u i) ∧ Der S 3 (B * ∑ i ∈ Finset.range k, u i) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact ⟨Submodule.zero_mem _, Der.zero⟩
    | succ k ih =>
      have h := ih (Nat.le_of_succ_le hk)
      have s := Nat.le_of_succ_le_succ hk
      rw [Finset.sum_range_succ, mul_add]
      exact ⟨Submodule.add_mem _ h.1 (hu k s), h.2.add (chain k s)⟩
  have s := partialSum (j+1) le_rfl
  have bound := affineDegree (Submodule.add_mem _ (Submodule.add_mem _ s.1 (hu j le_rfl)) ht)
  have p := pin.byAffine ((Nat.add_le_add_right bound 1).trans (by decide)) hB
  apply cancel hc
  convert diff (diff p (s.2.add (chain j le_rfl))) ann using 1
  rw [mul_sub, mul_smul_comm, mul_one]
  ring

#print axioms follow
#print axioms erase
end TernaryInterval
