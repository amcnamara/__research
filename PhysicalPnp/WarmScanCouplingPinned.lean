import PhysicalPnp.WarmScanCouplingBounds
import PhysicalPnp.WarmIsingInfluenceBounds

/-! Concrete three-quarter fugacity mixing for every pin pattern on the
degree-four unit-bond graph. The random site is chosen among the free spins. -/

namespace PhysicalPnp.WarmScanCoupling

open WarmIsingInfluence (Free pinnedEnergy Simple)
open GibbsLastUpdate (Spins)
noncomputable section

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem pinned_event (G : SignedCut.Network V J) (simple : Simple G)
    (degree : ∀ i, (GibbsPatterns.neighbors G i).card≤4)
    (pins : Finset V) (fixed : Spins V) [Nonempty (Free pins)] (k : ℕ)
    (event : Spins (Free pins) → Prop) [DecidablePred event] (x : Spins (Free pins)) :
    let E := pinnedEnergy G pins fixed
    |RandomScanLaws.atTime (scan E (z:=3/4) (by norm_num)) (budget (Fintype.card (Free pins)) k)
      (GibbsBarrier.mark event) x - GibbsPatterns.probability E (3/4:ℝ) event| ≤ (1/2:ℝ)^k :=
  bounded_event _ (by norm_num) (WarmIsingInfluence.pinned_sum G simple degree pins fixed) k event x

set_option synthInstance.maxSize 1024 in
theorem patch_event (neg : IsingPatchNetwork.Cable N → Bool) (pins : Finset (IsingPatchLayout.Spin N))
    (fixed : IsingPatchLayout.State N) [Nonempty (Free pins)] (k : ℕ) (event : Spins (Free pins) → Prop)
    [DecidablePred event] (x : Spins (Free pins)) :
    let E := pinnedEnergy (SignedCut.ofPatch neg) pins fixed
    |RandomScanLaws.atTime (scan E (z:=3/4) (by norm_num)) (budget (Fintype.card (Free pins)) k)
      (GibbsBarrier.mark event) x - GibbsPatterns.probability E (3/4:ℝ) event| ≤ (1/2:ℝ)^k :=
  bounded_event _ (by norm_num) (WarmIsingInfluence.patch_pinned_sum neg pins fixed) k event x

/-- When all sites are pinned, the unique free assignment is already at equilibrium. -/
theorem no_free_event {A : Type*} [Fintype A] [IsEmpty A] [DecidableEq A] (E : Spins A → ℕ)
    {z : ℝ} (positive : 0<z) (event : Spins A → Prop) [DecidablePred event] (x : Spins A) :
    GibbsPatterns.probability E z event = GibbsBarrier.mark event x := by
  classical
  have same (y : Spins A) : y=x := funext fun i => isEmptyElim i
  by_cases live : event x
  · have all : event=fun _ => True := funext fun y => propext (iff_true_intro (same y ▸ live))
    simp only [GibbsPatterns.probability,all,div_self (GibbsPatterns.total_pos E positive).ne']
    simp [GibbsBarrier.mark,all]
  · have void : event=fun _ => False := funext fun y => propext (iff_false_intro (same y ▸ live))
    simp [GibbsPatterns.probability,GibbsPatterns.mass,GibbsBarrier.mark,void]

end

end PhysicalPnp.WarmScanCoupling
