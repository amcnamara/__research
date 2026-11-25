import PhysicalPnp.IntervalVariationalIndex
import PhysicalPnp.FoldedPulseGroundDecision
import PhysicalPnp.FoldedPulseChamberSpan
import PhysicalPnp.FoldedPulseNodes

/-! The maximal dimension of a real C¹ trial space strictly below a
specified energy equals the number of satisfying assignments. A uniform
perturbation of the entire potential is allowed inside the stated gap. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula load)
open IntervalVariationalIndex (Family excess dimension)
open UnitIntervalKinetic (energy)
open Set

noncomputable section

private theorem upper_count (F : Formula n) {V : ℝ → ℝ} (cv : ContinuousOn V (Icc 0 1))
    {θ : ℝ} (upper : ∀ x ∈ Icc 0 1, V x-θ ≤ value F x-1/2) {d : ℕ}
    (given : dimension d V (dispersion n) θ) : d ≤ models F := by
  let point (s : ChamberSpan.Model F) := (pack n s.val Evaluator.Certificate.midpoint).val
  have budget : ((1/192:ℝ)/16^n) ≤ dispersion n := by
    rw [dispersion,←div_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have result := IntervalVariationalIndex.point_bound point (fun f smooth nodes => by
    have compared := IntervalVariationalIndex.monotone cv (continuous_value F).continuousOn upper smooth.continuous
    have nodal := node_bound F f smooth (fun s yes => nodes ⟨s,yes⟩)
    exact compared.trans (nodal.trans (mul_le_mul_of_nonneg_right budget (UnitIntervalKinetic.energy_nonneg _)))) given
  simpa only [Fintype.card_fin] using result

private theorem lower_family (F : Formula n) {V : ℝ → ℝ} (cv : ContinuousOn V (Icc 0 1))
    {θ t : ℝ} (margin : t < 257/512) (lower : ∀ x ∈ Icc 0 1, value F x-t ≤ V x-θ) :
    Family (ChamberSpan.Model F) V (dispersion n) θ := by
  refine ⟨ChamberSpan.synthesis F,ChamberSpan.smooth F,?_⟩
  intro a ne
  let f := ChamberSpan.wave F a
  have smooth := (ChamberSpan.smooth F a).continuous
  have energy_ := ChamberSpan.shifted F a
  change dispersion n*energy (deriv f) - coupling F f +
    (1/2)*(∫ x in (0:ℝ)..1, ‖f x‖^2) = (-1/512)*∑ s, (a s)^2 at energy_
  have mass : (∫ x in (0:ℝ)..1, ‖f x‖^2) = ∑ s, (a s)^2 := ChamberSpan.mass F a
  rw [mass] at energy_
  have delta := mul_pos (sub_pos.mpr margin) (ChamberSpan.coefficient_pos F a ne)
  have h : dispersion n*energy (deriv f) < excess (value F) t f := by
    rw [IntervalVariationalIndex.excess_eq _ (continuous_value F).continuousOn t smooth,mass]
    change dispersion n*energy (deriv f) < coupling F f-t*∑ s,(a s)^2
    linarith only [energy_,delta]
  exact h.trans_le (IntervalVariationalIndex.monotone (continuous_value F).continuousOn cv lower smooth)

/-- A public threshold and a uniform error radius work for every formula
size and every number of models. Every dimension up to the model count
is attained, and every larger dimension is excluded. -/
theorem index_stable (F : Formula n) (V : ℝ → ℝ) (cv : ContinuousOn V (Icc 0 1))
    {θ δ : ℝ} (close : ∀ x ∈ Icc 0 1, |V x-value F x| ≤ δ)
    (above : 1/2+δ ≤ θ) (below : θ+δ < 257/512) (d : ℕ) :
    dimension d V (dispersion n) θ ↔ d ≤ models F := by
  constructor
  · exact upper_count F cv (fun x hx => by linarith [(abs_le.mp (close x hx)).2])
  · intro fit
    apply IntervalVariationalIndex.attain_smaller (J:=ChamberSpan.Model F) _ fit
    exact lower_family F cv below (fun x hx => by linarith [(abs_le.mp (close x hx)).1])

theorem index_exact (F : Formula n) (d : ℕ) :
    dimension d (value F) (dispersion n) (1/2) ↔ d ≤ models F :=
  index_stable F _ (continuous_value F).continuousOn (δ:=0) (fun _ _ => by simp)
    (by norm_num) (by norm_num) d

theorem raw_index (w : Word) (V : ℝ → ℝ) (cv : ContinuousOn V (Icc 0 1))
    (close : ∀ x ∈ Icc 0 1, |V x-value (load w).source x| ≤ 1/2048) (d : ℕ) :
    dimension d V (dispersion (load w).names) (513/1024) ↔ d ≤ models (load w).source :=
  index_stable _ V cv close (by norm_num) (by norm_num) d

theorem raw_index_one (w : Word) (V : ℝ → ℝ) (cv : ContinuousOn V (Icc 0 1))
    (close : ∀ x ∈ Icc 0 1, |V x-value (load w).source x| ≤ 1/2048) :
    dimension 1 V (dispersion (load w).names) (513/1024) ↔ HistoryCNF.BinarySAT w :=
  (raw_index w V cv close 1).trans ((models_pos _).trans (RobustWitness.load_sat w))

end
end PhysicalPnp.FoldedSAT.Pulse
