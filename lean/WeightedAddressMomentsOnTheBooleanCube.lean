import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- A step of multiplication by a signed matrix series, in the
   Walsh basis. Edges are recorded at their upper endpoints. -/
namespace AddressMoment

open Finset
open scoped ComplexInnerProductSpace

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def energy (f : V → E) : ℝ := ∑ v, ‖f v‖^2

structure Layer (V E : Type*) [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  lev : V → ℕ
  down : V → Finset V
  small : ∀ v, (down v).card ≤ lev v
  near : ∀ v, ∀ w ∈ down v, lev v = lev w + 1
  up : V → V → E → E
  back : V → V → E → E
  adj : ∀ v w x y, ‖⟪x, back v w y⟫‖ = ‖⟪y, up v w x⟫‖
  origin : ∀ v w, up v w 0 = 0
  stop : ∀ v w, back v w 0 = 0
  contract : ∀ w x, ∑ v, ‖up v w x‖^2 ≤ ‖x‖^2

namespace Layer

variable (L : Layer V E)
open scoped Classical

def low (m : ℕ) (f : V → E) : Prop := ∀ v, m < L.lev v → f v = 0

noncomputable def step (f : V → E) (v : V) : E :=
  (∑ w ∈ L.down v, L.up v w (f w)) +
    ∑ u, if v ∈ L.down u then L.back u v (f u) else 0

theorem advance {f : V → E} {m : ℕ} (h : L.low m f) :
    L.low (m+1) (L.step f) := by
  intro v hv
  unfold step
  rw [sum_eq_zero (s := L.down v) (fun w hw => by
    rw [h w (by have := L.near v w hw; omega), L.origin])]
  rw [zero_add]
  apply sum_eq_zero
  intro u _
  split
  next hu => rw [h u (by have := L.near u v hu; omega), L.stop]
  rfl

def charge (g f : V → E) : ℝ :=
  ∑ v, ∑ w ∈ L.down v, ‖g v‖ * ‖L.up v w (f w)‖

theorem charge_sq {g : V → E} (f : V → E) {m : ℕ} (h : L.low m g) :
    L.charge g f ^ 2 ≤ m * energy g * energy f := by
  let x (v w : V) := if w ∈ L.down v then ‖g v‖ else 0
  let y (v w : V) := ‖L.up v w (f w)‖
  have ex : (∑ v, ∑ w, x v w ^ 2) ≤ m * energy g := by
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    simp only [x, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_const, nsmul_eq_mul]
    by_cases t : m < L.lev v
    · simp [h v t]
    · have tt := (L.small v).trans (le_of_not_gt t)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tt) (sq_nonneg _)
  have ey : (∑ v, ∑ w, y v w ^ 2) ≤ energy f := by
    rw [sum_comm]
    exact sum_le_sum fun w _ => L.contract w (f w)
  have ct := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun i => x i.1 i.2) (fun i => y i.1 i.2)
  simp only [Fintype.sum_prod_type] at ct
  have same : L.charge g f = ∑ v, ∑ w, x v w * y v w := by
    simp only [charge, x, y, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [same]
  exact ct.trans (mul_le_mul ex ey (by positivity) (by unfold energy; positivity))

theorem pair (g f : V → E) :
    ‖∑ v, ⟪g v, L.step f v⟫‖ ≤ L.charge g f + L.charge f g := by
  simp only [step, inner_add_right, inner_sum, sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    exact norm_inner_le_norm _ _
  · rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    simp only [apply_ite (inner (𝕜 := ℂ) (g _)), inner_zero_right, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [L.adj]
    exact norm_inner_le_norm _ _

theorem one_step {f : V → E} {m : ℕ} (h : L.low m f) :
    energy (L.step f) ≤ 4 * ((m:ℝ)+1) * energy f := by
  let g := L.step f
  have p : 0 ≤ energy g := by unfold energy; positivity
  have u : energy g ≤ L.charge g f + L.charge f g := by
    have a : ∑ v, ⟪g v, g v⟫ = (energy g:ℂ) := by
      simp [energy, inner_self_eq_norm_sq_to_K]
    have q := L.pair g f
    change ‖∑ v, ⟪g v, g v⟫‖ ≤ _ at q
    rw [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p] at q
    exact q
  have c := L.charge_sq f (L.advance h)
  have d := L.charge_sq g h
  rw [Nat.cast_succ] at c
  change L.charge g f ^ 2 ≤ _ * energy g * energy f at c
  have ee : 0 ≤ energy f * energy g := by unfold energy; positivity
  have e : energy g ^ 2 ≤ (4 * ((m:ℝ)+1) * energy f) * energy g := by
    have := pow_le_pow_left₀ p u 2
    nlinarith only [c,d,this,ee,sq_nonneg (L.charge g f - L.charge f g)]
  by_cases hh : 0 < energy g
  · exact le_of_mul_le_mul_right (by simpa [sq] using e) hh
  · exact le_trans (le_of_not_gt hh) (by unfold energy; positivity)

/-- The r-th iterate realizes the 2r-th matrix moment against
    any one vector, so the loss here need not contain dimension. -/
theorem powers (f : V → E) (h : L.low 0 f) (r : ℕ) :
    L.low r (L.step^[r] f) ∧
    energy (L.step^[r] f) ≤ 4 ^ r * r.factorial * energy f := by
  induction r with
  | zero => exact ⟨h, by simp⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨L.advance ih.1, (L.one_step ih.1).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

#print axioms AddressMoment.Layer.one_step
#print axioms AddressMoment.Layer.powers

end Layer
end AddressMoment
