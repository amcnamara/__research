import PhysicalPnp.FoldedPulseIntegral
import PhysicalPnp.HistoryWriterReduction

/-! A global power mean with an input-dependent order has a constant
decision gap. Its input moment can still be extremely small. The exact
integer threshold below identifies where taking the root changes the
required readout precision. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)

noncomputable section

def powerMean (F : Formula n) (p : ℕ) : ℝ :=
  (∫ x in (0:ℝ)..1, (value F x)^p) ^ ((p:ℝ)⁻¹)

theorem powerMean_eq (F : Formula n) {p : ℕ} (hp : 0 < p) :
    powerMean F p = ((models F : ℝ)/(((p:ℝ)+1)*4^n)) ^ ((p:ℝ)⁻¹) := by
  rw [powerMean,moment F p hp]

private theorem powerMean_nonneg (F : Formula n) {p : ℕ} (hp : 0 < p) :
    0 ≤ powerMean F p := by rw [powerMean_eq F hp]; positivity

theorem raise_mean (F : Formula n) {p : ℕ} (hp : 0 < p) :
    (powerMean F p)^p = (models F : ℝ)/(((p:ℝ)+1)*4^n) := by
  rw [powerMean_eq F hp,Real.rpow_inv_natCast_pow (by positivity) hp.ne']

/-- The half-height threshold can be tested entirely with natural
numbers when the model count is available. -/
theorem half_iff (F : Formula n) {p : ℕ} (hp : 0 < p) :
    1/2 ≤ powerMean F p ↔ (p+1)*4^n ≤ models F * 2^p := by
  have nonneg : 0 ≤ powerMean F p := powerMean_nonneg F hp
  rw [←pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1/2) nonneg hp.ne',
    raise_mean F hp,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Iff.rfl

def order (n : ℕ) : ℕ := 2*n+(n+1).size+2

theorem order_pos (n : ℕ) : 0 < order n := by simp [order]

theorem order_bound (n : ℕ) : order n + 1 ≤ 4*(n+1) := by
  have digits : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold order
  omega

theorem order_sufficient (n : ℕ) : (order n+1)*4^n ≤ 2^(order n) := by
  have sz : n+1 < 2^(n+1).size := Nat.lt_size_self _
  have factor : order n+1 ≤ 2^(n+1).size*4 := by have b := order_bound n; omega
  calc
    _ ≤ (2^(n+1).size*4)*4^n := Nat.mul_le_mul_right _ factor
    _ = _ := by simp only [order,pow_add,pow_mul]; norm_num; ring

/-- A unique model gives a strict obstruction for every positive order
through 2n, even with a perfectly calibrated noiseless power mean. -/
theorem low_order (F : Formula n) (one : models F = 1) {p : ℕ} (hp : 0 < p)
    (small : p ≤ 2*n) : powerMean F p < 1/2 := by
  apply lt_of_not_ge
  intro hhalf
  have needed := (half_iff F hp).mp hhalf
  rw [one,one_mul] at needed
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) small
  rw [pow_mul] at h
  norm_num at h
  have strict : 4^n < (p+1)*4^n := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show 1 < p+1 by omega) (by positivity : 0 < 4^n)
  omega

theorem mean_gap (F : Formula n) : if 0 < models F then 1/2 ≤ powerMean F (order n)
    else powerMean F (order n) = 0 := by
  split
  · rename_i yes
    rw [half_iff F (order_pos n)]
    exact (order_sufficient n).trans (Nat.le_mul_of_pos_left _ yes)
  · rename_i no
    have empty : models F = 0 := Nat.eq_zero_of_not_pos no
    rw [powerMean_eq F (order_pos n),empty,Nat.cast_zero,zero_div,Real.zero_rpow]
    exact inv_ne_zero (by exact_mod_cast (order_pos n).ne')

theorem approximate_read (F : Formula n) {r : ℝ}
    (err : |r-powerMean F (order n)| ≤ 1/8) : 1/4 < r ↔ ∃ s, F.eval s = true := by
  obtain ⟨lo,hi⟩ := abs_le.mp err
  rw [←models_pos]
  have h := mean_gap F
  split at h
  · rename_i yes
    exact iff_of_true (by linarith) yes
  · rename_i no
    exact iff_of_false (by linarith) no

def meanLanguage : Language := fun w =>
  let b := RobustWitness.load w
  decide (1/4 < powerMean b.source (order b.names))

theorem meanLanguage_eq : meanLanguage = HistoryCNF.binarySATLanguage := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [meanLanguage,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  exact (approximate_read _ (by simp)).trans (RobustWitness.load_sat w)

theorem mean_inP_iff : InP meanLanguage ↔ PEqualsNP := by
  rw [meanLanguage_eq,HistoryWriter.Reduction.raw_sat_iff]

end
end PhysicalPnp.FoldedSAT.Pulse
