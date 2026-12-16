import FirstOrderedControls
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace SelectingPublicPrefixes

/-- Each block contributes one hot vector, indexed by the *same* i. -/
theorem shared {B I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    {K : Type*} [Field K] (T : B → I × A → K) (x : B → A) (i : I) :
    (∀ b, (∑ y : I × A, T b y * (if y = (i,x b) then 1 else 0)) = 1)
      ↔ ∀ b, T b (i,x b) = 1 := by
  simp

/-- Different selectors may use quite different private extensions.
    Projected occupation at i and exclusion of earlier words suffice. -/
theorem cost {W I J K : Type*} [LinearOrder I] [Fintype I] [Fintype J] [Field K]
    (valid : W → Prop) (label : W → Option I) (feat : W → J → K)
    (read : I → (J → K) →ₗ[K] K)
    (hit : ∀ i, ∃ w, valid w ∧ label w = some i ∧ read i (feat w) ≠ 0)
    (prior : ∀ i j, j < i → ∀ w, valid w → label w = some j → read i (feat w) = 0) :
    Fintype.card I ≤ Fintype.card J := by
  choose w h using hit
  have hdim := FirstOrderedControls.count (K := K) (fun i => feat (w i)) read
    (fun i => (h i).2.2) (fun i j lt => prior i j lt (w j) (h j).1 (h j).2.1)
  simpa only [Module.finrank_pi] using hdim

#print axioms shared
#print axioms cost
end SelectingPublicPrefixes
