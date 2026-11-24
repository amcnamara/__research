import PhysicalPnp.PermutationPrimitiveWave
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A frequency in a permutation sector of size at most d is a rational
number of turns with denominator at most d. Its distance around the
circle from the first d-clock frequency is either zero or at least 1/d². -/
namespace PhysicalPnp.PermutationPrimitiveWave

open Equiv Equiv.Perm

noncomputable def tone (d : ℕ) := Complex.exp (2*(Real.pi:ℂ)*Complex.I/d)

theorem primitive_tone (d : ℕ) (pos : 0<d) : IsPrimitiveRoot (tone d) d :=
  Complex.isPrimitiveRoot_exp d pos.ne'

theorem denominators [Fintype V] (q : A→Perm V) (z : ℂ) (found : Present (controlled q) z) :
    ∃m,0<m ∧ m≤Fintype.card V ∧ ∃k,k<m ∧ (tone m)^k=z := by
  obtain ⟨a,f,⟨x,live⟩,wave⟩:=(controlled_present _ _).1 found
  let p:=q a
  let m:=Function.minimalPeriod p x
  have pos : 0<m := Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)
  have closed : (p^m) x=x := by
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod p x
  have power : z^m=1 := by
    apply mul_right_cancel₀ live
    rw [one_mul,←wave_pow p z f wave,closed]
  letI : NeZero m := ⟨pos.ne'⟩
  exact ⟨m,pos,Function.minimalPeriod_le_card,(primitive_tone m pos).eq_pow_of_pow_eq_one power⟩

noncomputable def circularDistance (u v : ℝ) := min |u-v| (1-|u-v|)

theorem separate_turns (d m k : ℕ) (size : 2≤d) (pos : 0<m) (bound : m≤d) (index : k<m)
    (diff : k*d≠m) : 1/(d:ℝ)^2 ≤ circularDistance ((k:ℝ)/m) (1/d) := by
  have mp : (0:ℝ)<m := by exact_mod_cast pos
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have md : (m:ℝ)≤d := by exact_mod_cast bound
  have dp2 : (2:ℝ)≤d := by exact_mod_cast size
  have denom : (0:ℝ)<m*d := mul_pos mp dp
  have delta : (1:ℝ)≤|(k:ℝ)*d-m| := by
    rcases lt_or_gt_of_ne diff with smaller|larger
    · have sep : (k:ℝ)*d+1≤m := by exact_mod_cast smaller
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have sep : (m:ℝ)+1≤k*d := by exact_mod_cast larger
      rw [abs_of_nonneg (by linarith)]
      linarith
  have frac : (k:ℝ)/m-1/d=(k*d-m)/(m*d) := by field_simp
  have absfrac := congrArg abs frac
  rw [abs_div,abs_of_pos denom] at absfrac
  have upper : (k:ℝ)/m≤1 := (div_le_one mp).2 (by exact_mod_cast index.le)
  have lower : (0:ℝ)≤(k:ℝ)/m := by positivity
  have small : 1/(d:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) dp2
  have positive : 0<1/(d:ℝ) := by positivity
  apply le_min
  · rw [absfrac]
    apply le_trans _ (div_le_div_of_nonneg_right delta denom.le)
    exact one_div_le_one_div_of_le denom (by nlinarith [mul_le_mul_of_nonneg_right md dp.le])
  · have both : |(k:ℝ)/m-1/d|≤1-1/d := abs_le.mpr ⟨by linarith,by linarith⟩
    have cmp : 1/(d:ℝ)^2≤1/d := one_div_le_one_div_of_le dp (by nlinarith)
    linarith

theorem resolved [Fintype V] (q : A→Perm V) (z : ℂ) (size : 2≤Fintype.card V)
    (found : Present (controlled q) z) (different : z≠tone (Fintype.card V)) :
    ∃m,0<m ∧ m≤Fintype.card V ∧ ∃k,k<m ∧ (tone m)^k=z ∧
      1/(Fintype.card V:ℝ)^2≤circularDistance ((k:ℝ)/m) (1/(Fintype.card V:ℝ)) := by
  obtain ⟨m,pos,bound,k,idx,eq⟩:=denominators q z found
  refine ⟨m,pos,bound,k,idx,eq,separate_turns _ _ _ size pos bound idx ?_⟩
  intro same
  have kpos : 0<k := by by_contra! zero; simp [show k=0 by omega] at same; omega
  have one : k=1 := by
    by_contra h
    have twice := Nat.mul_le_mul_right (Fintype.card V) (show 2≤k by omega)
    omega
  subst k
  simp only [one_mul] at same
  exact different (by simpa [←same] using eq.symm)

end PhysicalPnp.PermutationPrimitiveWave
