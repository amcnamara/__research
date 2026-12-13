/- Evaluations and selected multipliers on the public stable subspace.
The map q forgets classes that disappear one degree later. -/
namespace OneMoreDegree

variable {I V Z : Type} (B : I → V → V)

/-- Apply the selected factors in reverse list order. -/
def project (x : V) : List I → V
  | [] => x
  | i :: s => B i (project x s)

/-- All identities may hold only after applying q. No injectivity is needed. -/
theorem project_fixed (q : V → Z)
    (respects : ∀ i x y, q x = q y → q (B i x) = q (B i y))
    (idem : ∀ i x, q (B i (B i x)) = q (B i x))
    (comm : ∀ i j x, q (B i (B j x)) = q (B j (B i x)))
    (F : V → Bool) (keep : ∀ i x, F (B i x) = F x)
    (x : V) (hit : F x = true) (s : List I) :
    F (project B x s) = true ∧
    ∀ i ∈ s, q (B i (project B x s)) = q (project B x s) := by
  induction s with
  | nil =>
      exact ⟨hit, fun _ h => nomatch h⟩
  | cons j s ih =>
      constructor
      · exact (keep j (project B x s)).trans ih.1
      · intro i hi
        cases hi with
        | head => exact idem j (project B x s)
        | tail _ h =>
          exact (comm i j (project B x s)).trans (respects j _ _ (ih.2 i h))

#print axioms project_fixed
end OneMoreDegree
