import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Restrict a reported Boolean cut to a signed literal graph on every input.
The clause construction and the probability of passing the screen are
separate mathematical obligations. -/
namespace CollapseInactiveParityGates
open scoped BigOperators Classical
variable {α β : Type} [Fintype α] [Fintype β]

abbrev Bit := ZMod 2

def uses {γ : Type} (J : Finset γ) (f : (γ → Bit) → Bit) : Prop :=
  ∀ x y, (∀ j ∈ J, x j = y j) → f x = f y

def mask {γ : Type} [Fintype γ] (a : γ → Bit) (f : (γ → Bit) → Bit)
    (x : γ → Bit) : Bit :=
  (∑ j, a j * x j) + f x

def wires (i : β → α) (b c : β → Bit) (x : α → Bit) (j : β) : Bit :=
  c j + b j * x (i j)

noncomputable def folded (i : β → α) (a b : β → Bit) (k : α) : Bit :=
  ∑ j, if i j = k then a j * b j else 0

def correction (i : β → α) (a b c : β → Bit) (f : (β → Bit) → Bit)
    (x : α → Bit) : Bit :=
  (∑ j, a j * c j) + f (wires i b c x)

/-- The image may drop repeated positions. There is no injectivity
hypothesis and no restriction on the dummy input. -/
theorem full (i : β → α) (a b c : β → Bit) (J : Finset β)
    (f : (β → Bit) → Bit) (locality : uses J f) {h : ℕ} (size : J.card ≤ h) :
    (J.image i).card ≤ h ∧ uses (J.image i) (correction i a b c f) ∧
    ∀ x, mask (folded i a b) (correction i a b c f) x =
      mask a f (wires i b c x) := by
  refine ⟨Finset.card_image_le.trans size, ?_, ?_⟩
  · intro x y agree
    unfold correction
    congr 1
    apply locality
    intro j hj
    simp only [wires, agree (i j) (Finset.mem_image_of_mem i hj)]
  · intro x
    have hp : (∑ k, folded i a b k * x k) = ∑ j, (a j * b j) * x (i j) := by
      simp only [folded, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_mul]
    unfold mask
    rw [hp]
    simp only [wires, correction, mul_add, Finset.sum_add_distrib, mul_assoc]
    ac_rfl

/-- Each entry of a finite tape space has probability w. Cases rejected by
the screen use a fresh fair parity. Bad unscreened entries may fail with
certainty. The parameter e denotes the excess probability, not twice it. -/
theorem screened {ι : Type} [Fintype ι] (w hit good bad : ι → ℝ)
    (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (e : ℝ) (ep : 0 ≤ e)
    (localHit : ∀ i, 1/2 + e * good i - bad i / 2 ≤ hit i)
    (passed : 3/4 ≤ ∑ i, w i * good i)
    (missed : ∑ i, w i * bad i ≤ e / 2) :
    1/2 + e/2 ≤ ∑ i, w i * hit i := by
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (localHit i) (nn i))
  have calcSum : (∑ i, w i * (1/2 + e * good i - bad i / 2)) =
      (∑ i, w i) / 2 + e * (∑ i, w i * good i) - (∑ i, w i * bad i) / 2 := by
    simp only [mul_sub, mul_add, mul_div_assoc', mul_one, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm e]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [calcSum, total] at bound
  linarith [mul_le_mul_of_nonneg_left passed ep]

#print axioms full
#print axioms screened
end CollapseInactiveParityGates
