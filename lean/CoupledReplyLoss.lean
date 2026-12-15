import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

open scoped RealInnerProductSpace
open Finset

/-!
Quantitative version of the split comparison. Keep every reply effect
in one normalization. No commutation is assumed among these effects.

The scalar lemma uses f = t y² and g = t z, for one pair of eigenvalues.
The operator lemma uses R i the square root of the i-th Alice mean and
y i its square on the initial state. The protocol and the comparison to
the harmonic operator mean are in the accompanying working proof.
-/

namespace CoupledReplyLoss

/-- The extra loss after clearing the spectral denominator. -/
theorem scalar (t y z : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 8)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let D := y ^ 2 + (1-t)*z
    t^2 * (1 - t*y^2) * (y^2 - 1)^2 * D ≤
      ((y^2*z + 1 - t*y^2) * D - (2-t)^2 * y^2*z) * (1-t)^2 := by
  intro D
  have h : 0 ≤ 1 - t := by linarith
  have hd : 0 ≤ D := add_nonneg (sq_nonneg _) (mul_nonneg h hz)
  apply sub_nonneg.mp
  by_cases hsmall : y ≤ 2 - t
  · let A := t^3*y^2*(y+1)^2 + y*(2-y) + t*((1-t)*y^2 - 4*y + 5) + (1-7*t)
    have e : 0 ≤ (1-t)*y^2 - 4*y + 5 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1/5-t by linarith) (sq_nonneg y),
        sq_nonneg (2*y-5)]
    have ha : 0 ≤ A := add_nonneg
      (add_nonneg (add_nonneg (by positivity) (mul_nonneg hy (by linarith))) (mul_nonneg ht e))
      (by linarith)
    refine le_of_le_of_eq
      (show 0 ≤ (1-t)*y^2*(D-(2-t)*y)^2 + D*(y-1)^2*A by positivity) ?_
    unfold D A
    ring
  · have hb : 0 ≤ D - (2-t)^2 := by
      unfold D
      nlinarith only [mul_nonneg h hz, hsmall,
        mul_nonneg (show 0 ≤ y - (2-t) by linarith) (show 0 ≤ y + (2-t) by linarith)]
    have hi : 0 ≤ t*y^2 - 2*t + 1 := by linarith [mul_nonneg ht (sq_nonneg y)]
    refine le_of_le_of_eq
      (show 0 ≤ (D-(2-t)^2)*y^2*z*(1-t)^2 + (t*y^2-1)^2*(t*y^2-2*t+1)*D by
        positivity) ?_
    unfold D
    ring

variable {I E F : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem others (i : I) (v : I → F) :
    ‖(∑ j, v j) - v i‖ ^ 2 ≤
      ((Fintype.card I : ℝ) - 1) * ((∑ j, ‖v j‖ ^ 2) - ‖v i‖^2) := by
  classical
  let S := univ.erase i
  have h₁ : (∑ j, v j) - v i = ∑ j ∈ S, v j :=
    by rw [show S = univ.erase i from rfl, sum_erase_eq_sub (mem_univ i)]
  have h₂ : (∑ j, ‖v j‖ ^ 2) - ‖v i‖^2 = ∑ j ∈ S, ‖v j‖ ^ 2 :=
    by rw [show S = univ.erase i from rfl, sum_erase_eq_sub (mem_univ i)]
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hs : (S.card : ℝ) = (Fintype.card I : ℝ) - 1 := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub hp, Nat.cast_one]
  rw [h₁, h₂]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2)
  simpa only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one, hs] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => ‖v j‖)

/-- The Cauchy estimate through every complement of a single outcome. -/
theorem across (R : I → E →ₗ[ℝ] F) (frame : ∀ x, ∑ i, ‖R i x‖^2 = ‖x‖^2)
    (v : I → E) :
    (∑ i, ‖R i ((∑ j, v j) - v i)‖^2) ≤
    ((Fintype.card I : ℝ)-1) * ∑ i, (‖v i‖^2 - ‖R i (v i)‖^2) := by
  have h (i : I) : ‖R i ((∑ j, v j) - v i)‖^2 ≤
      ((Fintype.card I : ℝ)-1) * ((∑ j, ‖R i (v j)‖^2) - ‖R i (v i)‖^2) := by
    rw [map_sub, map_sum]
    exact others i (fun j => R i (v j))
  refine le_of_le_of_eq (sum_le_sum (fun i _ => h i)) ?_
  rw [← Finset.mul_sum, sum_sub_distrib, sum_sub_distrib, Finset.sum_comm]
  simp only [frame]

/-- Normalization is needed on the whole space. Only the single
vector y i = (R i)* (R i) w from each effect is used. -/
structure Outcomes (R : I → E →ₗ[ℝ] F) (w : E) (y : I → E) : Prop where
  unit : ‖w‖ ^ 2 = 1
  frame : ∀ x, ∑ i, ‖R i x‖^2 = ‖x‖^2
  apply : ∀ i x, ⟪R i w, R i x⟫ = ⟪y i, x⟫
  total : ∑ i, y i = w

variable {R : I → E →ₗ[ℝ] F} {w : E} {y : I → E}

theorem Outcomes.square (h : Outcomes R w y) : (∑ i, ‖y i‖^2) ≤ 1 := by
  have h₁ (i : I) : ‖y i‖^2 ≤ ‖R i w‖^2 := by
    have he := sq_nonneg ‖R i w - R i (y i)‖
    rw [norm_sub_sq_real, h.apply, real_inner_self_eq_norm_sq] at he
    have hf := single_le_sum (f := fun j => ‖R j (y i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [h.frame] at hf
    change ‖R i (y i)‖^2 ≤ ‖y i‖^2 at hf
    linarith only [he, hf]
  exact (sum_le_sum (fun i _ => h₁ i)).trans_eq ((h.frame w).trans h.unit)

private theorem term (h : Outcomes R w y) (i : I) (t u : ℝ) :
    (‖y i - t • w‖^2 - ‖R i (y i - t • w)‖^2) + ‖R i (y i - u • w)‖^2 =
    (1+2*t-2*u)*‖y i‖^2 - 2*t*⟪y i, w⟫ + t^2 + (u^2-t^2)*‖R i w‖^2 := by
  have e : ⟪R i (y i), R i w⟫ = ‖y i‖^2 := by
    rw [real_inner_comm, h.apply, real_inner_self_eq_norm_sq]
  simp only [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, e, h.unit]
  ring

theorem combined (h : Outcomes R w y) (t u : ℝ) :
    (∑ i, (‖y i - t • w‖^2 - ‖R i (y i - t • w)‖^2)) + (∑ i, ‖R i (y i - u • w)‖^2) =
    (1+2*t-2*u)*(∑ i, ‖y i‖^2) - 2*t + ((Fintype.card I : ℝ)-1)*t^2 + u^2 := by
  rw [← sum_add_distrib]
  simp_rw [term h]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← sum_inner, h.total, h.frame,
    real_inner_self_eq_norm_sq, h.unit, Finset.sum_const, nsmul_eq_mul, card_univ]
  ring

/-- The unavoidable loss on summing across every Alice reply. -/
theorem unavoidable (h : Outcomes R w y) (t : ℝ)
    (kc : 0 < (Fintype.card I : ℝ)) (ht : 2 * Fintype.card I * t ≤ 1) :
    ((Fintype.card I : ℝ) - 1)*t^2 ≤
      ∑ i, (‖y i - t • w‖^2 - ‖R i (y i - t • w)‖^2) := by
  let K := (Fintype.card I : ℝ)
  let u := 1-(K-1)*t
  have h₁ (i : I) :
      ‖R i ((∑ j, (y j - t • w)) - (y i - t • w))‖^2 =
      ‖R i (y i - u • w)‖^2 := by
    have he : ((∑ j, (y j - t • w)) - (y i - t • w)) = -(y i - u • w) := by
      rw [sum_sub_distrib, h.total, sum_const, card_univ]
      have hf : (Fintype.card I) • t • w = K • t • w := by
        simp only [K, Nat.cast_smul_eq_nsmul]
      rw [hf, smul_smul]
      unfold u
      rw [sub_mul, sub_smul, one_smul, sub_smul, one_mul]
      abel
    rw [he, map_neg, norm_neg]
  have h₂ := across R h.frame (fun i => y i - t • w)
  simp only [h₁] at h₂
  have h₃ : 0 ≤ (1+2*t-2*u)*((∑ i, ‖y i‖^2)-1) := by
    have : 1+2*t-2*u ≤ 0 := by unfold u K; linarith only [ht]
    exact mul_nonneg_of_nonpos_of_nonpos this (sub_nonpos.mpr h.square)
  apply le_of_mul_le_mul_left _ kc
  have e := combined h t u
  unfold u K at h₂ h₃ e
  linarith only [h₂, h₃, e]

/-- Sum the scalar estimate after applying the harmonic bound.
The hypothesis is the step obtained by joint functional calculus for
each individual pair of Alice and Bob means. -/
theorem sum_loss (h : Outcomes R w y) (t U b s : ℝ)
    (kc : 0 < (Fintype.card I : ℝ)) (ht : 2 * Fintype.card I * t ≤ 1)
    (hu : 0 < U)
    (spectral : t^2 / (1-t)^2 * (∑ i, (‖y i - t • w‖^2 - ‖R i (y i - t • w)‖^2)) ≤
      b/U + ((Fintype.card I : ℝ)-1)*t^2 - t*(2-t)*(s/U)) :
    let L := U*((Fintype.card I : ℝ)-1)
    t*(2-t)*s - L*t^2 + L*t^4/(1-t)^2 ≤ b := by
  intro L
  have hb := le_trans (mul_le_mul_of_nonneg_left (unavoidable h t kc ht)
    (show 0 ≤ t^2 / (1-t)^2 by positivity)) spectral
  have hm := mul_le_mul_of_nonneg_left hb hu.le
  have eb : U * (b / U) = b := by field_simp
  have es : U * (s / U) = s := by field_simp
  unfold L
  rw [mul_sub, mul_add, eb, mul_left_comm U (t * (2-t)), es] at hm
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

theorem calibrated (b s L : ℝ) (hL : 0 < L) (hs : 0 ≤ s)
    (h : let t := s/(L+s)
         t*(2-t)*s - L*t^2 + L*t^4/(1-t)^2 ≤ b) :
    s^2 / (L+s) + s^4 / (L*(L+s)^2) ≤ b := by
  have hd : 0 < L+s := by linarith
  have e : 1-s/(L+s) = L/(L+s) := by field_simp
  refine le_of_eq_of_le ?_ h
  dsimp
  rw [e]
  field_simp
  ring

/-- At L+1 labels this rules out even approaching the exact endpoint. -/
theorem endpoint (s f L : ℝ) (hl : 0 < L)
    (h : let t := 1/(L+1)
         t*(2-t)*s - L*t^2 + L*t^4/(1-t)^2 ≤ (s+L*f)/(L+1)) :
    1 / L^2 ≤ 1 - s + (L+1)*f := by
  have hd : 0 < L+1 := by linarith
  have e : 1-1/(L+1) = L/(L+1) := by field_simp
  dsimp at h
  rw [e] at h
  have e' : (s+L*f)/(L+1) -
        (1/(L+1)*(2-1/(L+1))*s - L*(1/(L+1))^2 +
          L*(1/(L+1))^4/(L/(L+1))^2) =
      L/(L+1)^2 * (1-s+(L+1)*f-1/L^2) := by
    field_simp
    ring
  have hh := sub_nonneg.mpr h
  rw [e'] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

theorem split (s f : ℝ) (hs : s ≤ 1)
    (h : 1 / (12 : ℝ)^2 ≤ 1 - s + (12+1)*f) :
    (s + 1 - f) / 2 ≤ 1 - 1 / 3744 := by
  linarith only [hs, h]

/-- Scalar inequality in the normalization of the means of the effects. -/
theorem spectral_loss (t f g : ℝ) (ht : 0 < t) (hu : t ≤ 1/8)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    t^2/(1-t)^2 * ((1-f)*(f-t)^2) ≤
      f*g + t^2*(1-f) - t*(2-t)^2*f*g/(f+(1-t)*g) := by
  have ht' : 0 < 1-t := by linarith
  have hw : 0 < (1-t)^2 := by positivity
  by_cases hp : f+(1-t)*g = 0
  · have h₁ : f = 0 := by linarith [mul_nonneg ht'.le hg]
    rw [hp, div_zero, h₁, zero_mul, sub_zero, zero_sub, neg_sq, zero_add, sub_zero, one_mul,
      div_mul_eq_mul_div]
    apply (div_le_iff₀ hw).mpr
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ ht.le (by linarith) 2
  let y := Real.sqrt (f/t)
  let z := g/t
  have h₁ : f = t*y^2 := by
    unfold y
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h₂ : g = t*z := by unfold z; field_simp
  have hd : 0 < y^2+(1-t)*z := by
    have h : 0 < f+(1-t)*g := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    rw [h₁, h₂] at h
    apply pos_of_mul_pos_right _ ht.le
    linarith only [h]
  let D := y^2+(1-t)*z
  have h₃ : t^2/(1-t)^2 * ((1-f)*(f-t)^2) =
      t^2 * (t^2 * (1-t*y^2) * (y^2-1)^2) / (1-t)^2 := by
    rw [h₁]
    ring
  have h₄ : f*g + t^2*(1-f) - t*(2-t)^2*f*g/(f+(1-t)*g) =
      t^2 * (((y^2*z + 1 - t*y^2)*D - (2-t)^2*y^2*z)) / D := by
    have h₅ : f+(1-t)*g = t*D := by rw [h₁, h₂]; unfold D; ring
    rw [h₅, h₁, h₂]
    have hD : 0 < D := hd
    field_simp
    ring
  rw [h₃, h₄]
  apply (div_le_div_iff₀ hw hd).mpr
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  simpa only [D, mul_assoc] using scalar t y z ht.le hu (Real.sqrt_nonneg _) (div_nonneg hg ht.le)

#print axioms scalar
#print axioms across
#print axioms unavoidable
#print axioms sum_loss
#print axioms calibrated
#print axioms endpoint
#print axioms split
#print axioms spectral_loss

end CoupledReplyLoss
