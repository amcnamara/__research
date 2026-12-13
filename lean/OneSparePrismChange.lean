import SixRegularPrism

namespace OneSparePrismChange

open SixRegularPrism

set_option synthInstance.maxSize 2048

abbrev Sink (a b u v : Bool) : Prop := Head u true v a ∧ Head v true a b
abbrev Routed (a b u v z : Bool) : Prop :=
  Head u true v z ∧ Head v true a z ∧ Head z true a b

/-- Only the two last red heads and the new red head. No restriction on
the penultimate or last chain bit is built in. -/
theorem projection : ∀ a b u v z : Bool, (b = true → a = true) →
    (Routed a b u v z ↔ Sink a b u v ∧
      (z = true → a = true) ∧ (z = false → ¬(u = true ∧ v = false))) := by
  decide

theorem extension : ∀ a b u v : Bool, (b = true → a = true) →
    Sink a b u v → Routed a b u v a := by
  decide

/-- Both edited inactive heads still have their second successor.
The premise follows separately from rail propagation and the terminal test. -/
theorem inactive : ∀ s x y z : Bool, (s = true → y = true) →
    (Head s true x y ↔ Head s true z y) := by
  decide

/-- The old solution list S is supplied. The first two terms count
extensions at 1 and 0, respectively, by projection. -/
theorem count {ι : Type*} (S : Finset ι) (a u v : ι → Bool)
    (unique : (S.filter fun i => ¬ a i = true).card = 1) :
    (S.filter fun i => a i = true).card +
      (S.filter fun i => ¬(u i = true ∧ v i = false)).card +
      1 + (S.filter fun i => u i = true ∧ v i = false).card = 2 * S.card := by
  have h := S.filter_card_add_filter_neg_card_eq_card (fun i => a i = true)
  have k := S.filter_card_add_filter_neg_card_eq_card
    (fun i => u i = true ∧ v i = false)
  omega

/-- Two-name marginal: use the 3/4 floor and finite rounding and heat budget. -/
theorem finite {lo hi coin target δ : ℝ}
    (left : 3/4 ≤ lo) (right : hi ≤ 1 - 8*δ) (small : 0 < δ)
    (roundLo : (lo + hi)/2 - δ ≤ coin) (roundHi : coin ≤ (lo + hi)/2)
    (lower : lo - δ ≤ target) (upper : target ≤ hi + δ) :
    |coin - target| < 1/8 := by
  rw [abs_lt]
  constructor <;> linarith

theorem gap {p q ε : ℝ}
    (lo : p ≤ 3/4 + ε/2) (hi : 1 - ε/2 ≤ q) (x y : ℝ)
    (xerr : |x-p| ≤ 1/8-ε) (yerr : |y-q| ≤ 1/8-ε) :
    x ≤ 7/8-ε/2 ∧ 7/8+ε/2 ≤ y := by
  rw [abs_le] at xerr yerr
  constructor <;> linarith

#print axioms projection
#print axioms extension
#print axioms inactive
#print axioms count
#print axioms finite
#print axioms gap
end OneSparePrismChange
