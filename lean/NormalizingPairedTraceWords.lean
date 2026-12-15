import Mathlib.Tactic

/- Paired products of the original reference blocks are tested inside the
smaller algebra, followed by a single power of the density on its support. -/
namespace NormalizingPairedTraceWords

theorem intoStable {A : Type*} [Monoid A] (Φ : A →* A) (r : A)
    (h : ∀ x : A, r * x = Φ x * r)
    (S : Submonoid A) (step : ∀ x ∈ S, Φ x ∈ S)
    (w : List A) (mem : ∀ x ∈ w, x ∈ S) :
    ∃ v ∈ S, (w.map (· * r)).prod = v * r ^ w.length := by
  induction w with
  | nil => exact ⟨1, S.one_mem, by simp⟩
  | cons x xs ih =>
    obtain ⟨v, hv, he⟩ := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    refine ⟨x * Φ v, S.mul_mem (mem x (by simp)) (step v hv), ?_⟩
    rw [List.map_cons, List.prod_cons, he, List.length_cons, pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc r v, h v, mul_assoc]

end NormalizingPairedTraceWords
#print axioms NormalizingPairedTraceWords.intoStable
