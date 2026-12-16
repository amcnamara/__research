import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- For a Krawtchouk column, y i is the normalized mean parity sign
at weight i of the tested mask. The recurrence uses the ratio
a i = (i+1)/(N-i-1). The reflected column is equal when the number
of changed sites is even. -/

namespace EvenAnnulus

def energy (c x y : ℝ) := x^2 + y^2 - 2*c*x*y

lemma contracts (c u x y : ℝ) (hl : 0 ≤ u) (hr : u ≤ 1) :
    energy c y (c*y + u*(c*y-x)) ≤ energy c x y := by
  have p : 0 ≤ (1-u^2)*(c*y-x)^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  unfold energy
  linarith only [p]

lemma barrier {x y c u : ℝ} (hc : 2/25 ≤ c) (hc' : c ≤ 1/8)
    (hu : 0 ≤ u) (hu' : u ≤ 1/999)
    (hx : 0 ≤ x) (hy : x/25 ≤ y) (hy' : y ≤ x/8) :
    y/25 ≤ c*y + u*(c*y-x) ∧ c*y + u*(c*y-x) ≤ y/8 := by
  have hy0 : 0 ≤ y := by linarith
  have hl := mul_le_mul_of_nonneg_right hc hy0
  have hr := mul_le_mul_of_nonneg_right hc' hy0
  have hm : 0 ≤ u*(c*y) := mul_nonneg hu (by linarith)
  constructor
  · linarith only [hl, hm, hy, hy0, mul_le_mul_of_nonneg_right hu' hx]
  · linarith only [hr, mul_nonpos_of_nonneg_of_nonpos hu (show c*y-x ≤ 0 by linarith)]

variable (y a : ℕ → ℝ) (c : ℝ) (s j : ℕ)
    (hc : 2/25 ≤ c) (hc' : c ≤ 1/8)
    (hz : y 0 = 1) (hf : y 1 = c)
    (rec : ∀ i, i < j → y (i+2) = c*y (i+1)+a i*(c*y (i+1)-y i))
    (bounds : ∀ i, i < j → 0 ≤ a i ∧ a i ≤ 1)
    (small : ∀ i, i < s → a i ≤ 1/999)
include hc hc' hz hf rec bounds small

lemma early (i : ℕ) (his : i ≤ s) (hij : i ≤ j) :
    0 ≤ y i ∧ y i ≤ (1/8)^i ∧
    y i / 25 ≤ y (i+1) ∧ y (i+1) ≤ y i / 8 := by
  induction i with
  | zero =>
    rw [hz, show (0:ℕ)+1 = 1 from rfl, hf, pow_zero]
    constructor
    · norm_num
    exact ⟨le_rfl, by linarith, by linarith⟩
  | succ i ih =>
    obtain ⟨l,u,l',u'⟩ := ih (by omega) (by omega)
    have h : i < j := by omega
    refine ⟨by linarith, ?_, ?_⟩
    · rw [pow_succ]
      linarith
    rw [show i.succ+1 = i+2 from rfl, rec i h]
    exact barrier hc hc' (bounds i h).1 (small i (by omega)) l l' u'

theorem annulus :
    -(2*(1/8)^s) ≤ y j := by
  by_cases h : j ≤ s
  · have b := (early y a c s j hc hc' hz hf rec bounds small j h le_rfl).1
    exact le_trans (neg_nonpos.mpr (by positivity)) b
  have hj : s ≤ j := by omega
  obtain ⟨l,u,l',u'⟩ := early y a c s j hc hc' hz hf rec bounds small s le_rfl hj
  let b : ℝ := (1/8)^s
  have h0 : 0 ≤ b := by positivity
  have h1 : 0 ≤ y (s+1) := by linarith
  have h2 : y (s+1) ≤ b := by change y s ≤ b at u; linarith
  have base : energy c (y s) (y (s+1)) ≤ 2*b^2 := by
    change y s ≤ b at u
    have h3 : 0 ≤ 2*c*y s*y (s+1) :=
      mul_nonneg (mul_nonneg (by linarith) l) h1
    unfold energy
    nlinarith
  have all (i : ℕ) (ls : s ≤ i) (lj : i ≤ j) :
      energy c (y i) (y (i+1)) ≤ 2*b^2 := by
    induction i, ls using Nat.le_induction with
    | base => exact base
    | succ i _ ih =>
      have p : i < j := by omega
      rw [show i.succ+1 = i+2 from rfl, rec i p]
      exact (contracts _ _ _ _ (bounds i p).1 (bounds i p).2).trans (ih (by omega))
  have a1 := all j hj le_rfl
  have a2 : 0 ≤ (1/2-c^2)*(y j)^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have a3 := sq_nonneg (y (j+1)-c*y j)
  unfold energy at a1
  have a4 : y j ^2 ≤ 4*b^2 := by linarith only [a1,a2,a3]
  change -(2*b) ≤ y j
  nlinarith

#print axioms EvenAnnulus.annulus

end EvenAnnulus
