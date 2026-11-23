import PhysicalPnp.WarmPatchContact
import PhysicalPnp.PinnedChainReadout

/-! A fixed majority test on the equality of two microscopic spins reads
any chosen cable sign from 192 independent warm equilibrium preparations. -/

namespace PhysicalPnp.WarmContactTrials

open IsingPatchNetwork (Cable Patches)
open WarmPatchElimination (z)
open private threshold_lower threshold_upper from PhysicalPnp.PinnedChainReadout

theorem rate_mem (signs : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ)
    (nonneg : ∀ a, 0 ≤ w a) (support : ∃ a, 0 < w a) :
    WarmPatchContact.read signs e w ∈ Set.Icc (0:ℚ) 1 := by
  have den := WarmPatchObservations.mass_pos signs w nonneg support
  have h (x : IsingPatchLayout.State N) : 0 ≤ z^IsingSignedPatch.physicalEnergy signs x :=
    pow_nonneg (by norm_num [WarmPatchElimination.z]) _
  constructor
  · apply div_nonneg _ den.le
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (nonneg _)
    split <;> first | exact h x | exact le_rfl
  · apply (div_le_one den).mpr
    rw [WarmPatchObservations.microscopic_mass]
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (nonneg _)
    split <;> first | exact le_rfl | exact h x

def reader := PinnedChainReadout.threshold 96 192

theorem success (signs : Cable N → Bool) (e : Cable N) (w : Patches N → ℚ)
    (nonneg : ∀ a, 0 ≤ w a) (support : ∃ a, 0 < w a) :
    let p : ℝ := WarmPatchContact.read signs e w
    if signs e then reader.accept p ≤ 1/3 else 2/3 ≤ reader.accept p := by
  let p : ℝ := WarmPatchContact.read signs e w
  have range := rate_mem signs e w nonneg support
  have hr : p ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [p]; exact_mod_cast range.1, by dsimp [p]; exact_mod_cast range.2⟩
  have bounds := WarmPatchContact.bands signs e w nonneg support
  change if signs e then reader.accept p ≤ 1/3 else 2/3 ≤ reader.accept p
  cases s : signs e with
  | false =>
    simp only [s, Bool.false_eq_true, if_false, if_true] at bounds
    have margin : (9:ℝ)/16 ≤ p := by
      have cast := (Rat.cast_le (K := ℝ)).mpr bounds
      simpa only [p,Rat.cast_div,Rat.cast_ofNat] using cast
    have yes := threshold_lower hr (r:=12) (by norm_num) 96 192 (by push_cast; linarith only [margin])
    change 2/3 ≤ (PinnedChainReadout.threshold 96 192).accept p
    push_cast at yes
    linarith only [yes]
  | true =>
    simp only [s, Bool.false_eq_true, if_false, if_true] at bounds
    have margin : p ≤ (7:ℝ)/16 := by
      have cast := (Rat.cast_le (K := ℝ)).mpr bounds
      simpa only [p,Rat.cast_div,Rat.cast_ofNat] using cast
    have no := threshold_upper hr (r:=12) (by norm_num) 96 192 (by push_cast; linarith only [margin])
    change (PinnedChainReadout.threshold 96 192).accept p ≤ 1/3
    push_cast at no
    linarith only [no]

end PhysicalPnp.WarmContactTrials
