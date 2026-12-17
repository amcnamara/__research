import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Ring

/- For a function of complex angles, every fixed configuration of imaginary
   parts has a supremum over the real phases. Given bounded strips, uniform
   upper bounds propagate to averages of configurations. The configurations
   may come from overlapping rather than disjoint sets of split variables. -/
namespace SplitNoise
noncomputable section
open Finset Complex Complex.HadamardThreeLines

variable {E A : Type*} [Fintype A]

def band (F : (E → ℂ) → ℂ) (M : ℝ) : Set (E → ℝ) :=
  {u | ∀ y : E → ℂ, (∀ e, (y e).im = u e) → ‖F y‖ ≤ M}

def along (F : (E → ℂ) → ℂ) (x u v : E → ℝ) (z : ℂ) : ℂ :=
  F fun e => x e + I * ((1-z) * u e + z * v e)

def onStrips (F : (E → ℂ) → ℂ) : Prop :=
  ∀ x u v : E → ℝ, DiffContOnCl ℂ (along F x u v) (verticalStrip 0 1) ∧
    BddAbove ((norm ∘ along F x u v) '' verticalClosedStrip 0 1)

theorem convex_band {F : (E → ℂ) → ℂ} {M : ℝ} (hM : 0 < M) (hF : onStrips F) :
    Convex ℝ (band F M) := by
  intro u hu v hv a b ha hb hab y hy
  let x := fun e => (y e).re
  have hh := hF x u v
  have atLeft : ∀ z ∈ re ⁻¹' {0}, ‖along F x u v z‖ ≤ M := by
    intro z hz
    change z.re = 0 at hz
    apply hu
    intro e
    simp [hz]
  have atRight : ∀ z ∈ re ⁻¹' {1}, ‖along F x u v z‖ ≤ M := by
    intro z hz
    change z.re = 1 at hz
    apply hv
    intro e
    simp [hz]
  have inside : (b : ℂ) ∈ verticalClosedStrip 0 1 := by
    exact ⟨hb, by simp only [ofReal_re]; linarith⟩
  have bd := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ inside hh.1 hh.2 atLeft atRight
  rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one] at bd
  have eq : along F x u v b = F y := by
    unfold along
    congr 1
    funext e
    have h : (y e).im = a * u e + b * v e := hy e
    apply Complex.ext <;> simp [x, h, show 1 - b = a by linarith]
  rwa [eq] at bd

theorem simultaneous {F : (E → ℂ) → ℂ} {M : ℝ} (hM : 0 < M) (hF : onStrips F)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (w : A → E → ℝ) (hw : ∀ i e, 0 ≤ w i e)
    (boxes : ∀ i u, (∀ e, |u e| ≤ w i e) → u ∈ band F M)
    (y : E → ℂ) (hy : ∀ e, |(y e).im| ≤ ∑ i, p i * w i e) :
    ‖F y‖ ≤ M := by
  let W := fun e => ∑ i, p i * w i e
  let t := fun e => (y e).im / W e
  let u := fun i e => w i e * t e
  have norm_t (e) : |t e| ≤ 1 := by
    by_cases h : W e = 0
    · simp [t, h]
    · have pos : 0 < W e := lt_of_le_of_ne (le_trans (abs_nonneg _) (hy e)) (Ne.symm h)
      rw [show t e = (y e).im / W e from rfl, abs_div, abs_of_pos pos]
      exact (div_le_one pos).mpr (hy e)
  have mem (i) : u i ∈ band F M := by
    apply boxes
    intro e
    rw [show u i e = _ from rfl, abs_mul, abs_of_nonneg (hw i e)]
    exact mul_le_of_le_one_right (hw i e) (norm_t e)
  have comb : (∑ i, p i • u i) ∈ band F M :=
    (convex_band hM hF).sum_mem (fun i _ => hp i) hp1 (fun i _ => mem i)
  apply comb
  intro e
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, u, ← mul_assoc, ← sum_mul]
  change (y e).im = W e * ((y e).im / W e)
  by_cases h : W e = 0
  · have : |(y e).im| ≤ W e := hy e
    rw [h] at this
    simp [abs_nonpos_iff.mp this]
  exact (mul_div_cancel₀ _ h).symm

#print axioms convex_band
#print axioms simultaneous
end
end SplitNoise
