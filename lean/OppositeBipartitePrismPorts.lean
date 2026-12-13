import Mathlib.Tactic

noncomputable section

namespace OppositeBipartitePrismPorts

structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Insert one K7,7 with its terminal edge missing, followed by one bond. -/
def step (w : Weights) : Weights :=
  ⟨191*w.a + 65*w.b, 127*w.a + 64*w.b, 191*w.c + 65*w.d, 127*w.c + 64*w.d⟩

def chain : ℕ → Weights
  | 0 => ⟨1,1,1,0⟩
  | n+1 => step (chain n)

def defect (w : Weights) := w.b*w.c - w.a*w.d

theorem determinant (n : ℕ) : defect (chain n) = 3969^n := by
  induction n with
  | zero => norm_num [defect, chain]
  | succ n ih =>
      rw [chain, pow_succ, ← ih]
      unfold step defect
      dsimp
      ring

theorem terminals (n : ℕ) :
    let w := chain n
    w.b = w.c ∧ 127*(w.a-w.b) = 65*w.d ∧ 0 ≤ w.d ∧ 191^n ≤ w.b := by
  induction n with
  | zero => norm_num [chain]
  | succ n ih =>
      obtain ⟨hs,hr,hd,hb⟩ := ih
      rw [chain]
      dsimp only [step]
      have hb₀ : 0 ≤ (chain n).b := le_trans (by positivity) hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · rw [pow_succ]
        linarith

def loss (n : ℕ) := defect (chain n) / ((chain n).b * (chain n).c)

theorem loss_bound (n : ℕ) : 0 ≤ loss n ∧ loss n ≤ (1/4:ℝ)^n := by
  obtain ⟨hs,_,_,hb⟩ := terminals n
  have hb₀ : 0 < (chain n).b := lt_of_lt_of_le (by positivity) hb
  rw [loss, determinant, ← hs, div_pow, one_pow]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  refine le_trans ?_ (mul_self_le_mul_self (by positivity) hb)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

variable {ι : Type*} [Fintype ι]

/-- A general loss of mass, allowing arbitrary dependence and zero weights. -/
theorem normalize (w m f : ι → ℝ) (e : ℝ) (he : 0 ≤ e) (he₁ : e < 1)
    (h : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i)
    (hm : ∀ i, 1-e ≤ m i ∧ m i ≤ 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |(∑ i, w i * m i * f i) / (∑ i, w i * m i) -
      (∑ i, w i * f i) / (∑ i, w i)| ≤ e := by
  let W := ∑ i, w i
  let V := ∑ i, w i * m i
  have hv : (1-e)*W ≤ V := by
    dsimp [V,W]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm i).1 (h i)
  have v₀ : 0 < V := lt_of_lt_of_le (mul_pos (by linarith) hZ) hv
  have vw : V ≤ W := Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (h i) (hm i).2
  have aux (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
      (∑ i, w i * g i) / W - (∑ i, w i * m i * g i) / V ≤ e := by
    let S := ∑ i, w i * g i
    let T := ∑ i, w i * m i * g i
    have small : (1-e)*S ≤ T := by
      dsimp [S,T]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, mul_comm (1-e)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm i).1 (h i)) (hg i).1
    have le : S ≤ W := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (h i) (hg i).2
    have pos : 0 ≤ T := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hg i).1
      exact mul_nonneg (h i) (le_trans (by linarith) (hm i).1)
    have up : T/W ≤ T/V := div_le_div_of_nonneg_left pos v₀ vw
    change S/W-T/V ≤ e
    refine le_trans (sub_le_sub_left up _) ?_
    rw [← sub_div, div_le_iff₀ hZ]
    linarith only [small, mul_le_mul_of_nonneg_left le he]
  apply abs_sub_le_iff.mpr
  refine ⟨?_, aux f hf⟩
  have g := aux (fun i => 1-f i) (by
    intro i
    obtain ⟨h₁,h₂⟩ := hf i
    exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_div,
    show (∑ i, w i) = W from rfl,
    show (∑ i, w i * m i) = V from rfl, div_self v₀.ne',
    div_self (show W ≠ 0 from hZ.ne')] at g
  change (∑ i, w i * m i * f i) / V - (∑ i, w i * f i) / W ≤ e
  linarith only [g]

/-- Retaining both occupied endpoints of j i chains multiplies the ideal
    product weight at i by the indicated power. -/
theorem event (n U : ℕ) (w f : ι → ℝ) (j : ι → ℕ)
    (h : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, w i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hj : ∀ i, j i ≤ U)
    (hU : (U:ℝ)*loss n < 1) :
    |(∑ i, w i * (1-loss n)^(j i) * f i) / (∑ i, w i * (1-loss n)^(j i)) -
      (∑ i, w i * f i) / (∑ i, w i)| ≤ (U:ℝ)*loss n := by
  obtain ⟨h₀,h₁⟩ := loss_bound n
  have lo : loss n ≤ 1 := h₁.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine normalize w (fun i => (1-loss n)^(j i)) f _ (by positivity) hU h hZ ?_ hf
  intro i
  refine ⟨?_, pow_le_one₀ (by linarith) (by linarith)⟩
  have bound : (j i:ℝ) ≤ U := by exact_mod_cast hj i
  have b := one_add_mul_le_pow (show -2 ≤ -loss n by linarith) (j i)
  rw [sub_eq_add_neg (1:ℝ) (loss n)]
  linarith only [b, mul_le_mul_of_nonneg_right bound h₀]

#print axioms determinant
#print axioms terminals
#print axioms loss_bound
#print axioms normalize
#print axioms event

end OppositeBipartitePrismPorts
