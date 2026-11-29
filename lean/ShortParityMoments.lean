import ShortParityGram
import ShortParityCorners
import ShortParityTernaryRadius

/-! End-to-end normalization, positivity and ternary localization at the certified degree. -/
namespace ShortParity

def FeasibleOver (X : System r n) (d : Nat) {K : Type u} [Zero K] [Add K] [Mul K] [LE K]
    (L : ScalarLaws K) : Prop :=
  moment X d emptyMask = 1 ∧
  (∀ (xs : List (Index n d)) (a : Index n d → K),
    0 ≤ total xs (fun i => total xs (fun j => a i * L.embed (gram X i j) * a j))) ∧
  (∀ (j : Fin r) (a b c : Fin n), X.row j = subword a b c true true true →
    ∀ u v w : Bool, (u ^^ (v ^^ w)) ≠ X.charge j →
      ∀ T, weight T + 3 ≤ 2*d → cornerNumerator X d T a b c u v w = 0)

variable {r n d : Nat} {X : System r n}

theorem finite_moments (h : Criterion X d) {K : Type u} [Zero K] [Add K] [Mul K] [LE K]
    (L : ScalarLaws K) (hz : (0:K) ≤ 0) (ha : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (hs : ∀ x : K, 0 ≤ x*x) : FeasibleOver X d L := by
  refine ⟨?_, gram_psd L h hz ha hs, false_corner X h⟩
  have rep : Rep X d emptyMask emptyMask := ⟨by simp, boundary_empty _⟩
  rw [h.value (by simp) rep, dot_empty]; rfl

/-- The original 8d premise suffices, including d=0, for every incidence system. -/
theorem original_horizon (h : Expansion X d) {K : Type u} [Zero K] [Add K] [Mul K] [LE K]
    (L : ScalarLaws K) (hz : (0:K) ≤ 0) (ha : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (hs : ∀ x : K, 0 ≤ x*x) : FeasibleOver X d L :=
  finite_moments h L hz ha hs

/-- Strict expansion through H gives d=floor((3H+8)/20) on proper triples, for H≥4. -/
theorem improved_horizon (tern : ∀ j, weight (X.row j) = 3)
    (H : Nat) (enough : 4 ≤ H) (h : StrictThrough X H)
    {K : Type u} [Zero K] [Add K] [Mul K] [LE K] (L : ScalarLaws K)
    (hz : (0:K) ≤ 0) (ha : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x+y)
    (hs : ∀ x : K, 0 ≤ x*x) : FeasibleOver X ((3*H+8)/20) L := by
  apply finite_moments _ L hz ha hs
  exact strict_ternary_criterion tern (by omega) H (by omega) (by omega) h

#print axioms original_horizon
#print axioms improved_horizon

end ShortParity
