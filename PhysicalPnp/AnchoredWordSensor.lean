import PhysicalPnp.AnchoredWordLocation

/-! A finite readout for the compact mesh. Probe each midpoint once.
Both the probe position and the reported amplitude may vary adversarially
within the displayed tolerances. -/
namespace PhysicalPnp.AnchoredWord.Sensor

noncomputable def center (i : Fin m) : ℝ := ((i.val:ℝ)+1/2)/m

theorem probe (a : Vector Bool m) (i : Fin m) (y reading : ℝ)
    (position : |y-center i| ≤ 1/(16*(m:ℝ)))
    (amplitude : |reading-2*RobustWitness.Mesh.normalized a y| ≤ 1) :
    (a.get i = true → reading ≤ -1/2) ∧ (a.get i = false → 1/2 ≤ reading) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast i.pos
  have mid : (m:ℝ)*center i = i.val+1/2 := by unfold center; field_simp; ring
  have dist : |(m:ℝ)*y - m*center i| ≤ 1/16 := by
    rw [←mul_sub,abs_mul,abs_of_pos pos]
    calc (m:ℝ)*|y-center i| ≤ m*(1/(16*m)) := mul_le_mul_of_nonneg_left position pos.le
         _ = 1/16 := by field_simp; ring
  have diff := (RobustWitness.Mesh.error a ((m:ℝ)*y) ((m:ℝ)*center i)).trans (mul_le_mul_of_nonneg_left dist (by norm_num))
  rw [mid, (RobustWitness.Mesh.knots a i).2.1] at diff
  change |reading-2*RobustWitness.Mesh.curve a ((m:ℝ)*y)| ≤ 1 at amplitude
  obtain ⟨lo,hi⟩ := abs_le.mp amplitude
  constructor <;> intro bit <;> rw [bit] at diff <;>
    norm_num [RobustWitness.Mesh.amplitude, abs_le] at diff <;> linarith

theorem scan (h : ℕ) (w : Word) (n : ℕ) (rs : List Ban)
    (loaded : AnchoredWordCNF.load h w = some ⟨n,rs⟩)
    (positions readings : Fin (states rs).length → ℝ)
    (position : ∀ i, |positions i-center i| ≤ 1/(16*((states rs).length:ℝ)))
    (amplitude : ∀ i, |readings i-field rs n (positions i)| ≤ 1) :
    (∃ i, readings i < 0) ↔ HistoryCNF.BinarySAT w := by
  rw [AnchoredWordCNF.raw_iff h w n rs loaded, ←flags_iff]
  apply exists_congr
  intro i
  have measured := probe (flags rs n) i _ _ (position i) (amplitude i)
  cases b : (flags rs n).get i
  · have lower := measured.2 b
    simp only [Bool.false_eq_true, iff_false]
    linarith
  · have upper := measured.1 b
    simp only [iff_true]
    linarith

end PhysicalPnp.AnchoredWord.Sensor
