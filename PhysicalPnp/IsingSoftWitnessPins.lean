import PhysicalPnp.IsingPinnedClamps
import PhysicalPnp.IsingWitnessSearch

/-! Replace immovable boundary spins by finite local field energies. Each wrong
spin costs λ. A matching model reaches the same floor for any positive λ. -/

namespace PhysicalPnp.IsingSoftWitnessPins

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order floor energy)
open IsingPinnedFeasibility (address gauge selector variablePort Improves Matches)
open IsingPinnedClamps (Clamps Fix Requested specified channel row)

def target (p : Fin d → Option Bool) (g : Bool) : Requested p → Bool
  | .inl false => g
  | .inl true => !g
  | .inr i => IsingGaugeGrid.flipBit g ((p i.val).getD false)

def defects (F : Formula d) (p : Fin d → Option Bool) (g : Bool) (s : State F) : ℕ :=
  (Finset.univ.filter fun u : Requested p × Fin (2*order F+1) =>
    s (address F (channel p u.1) (row (order F) u.2)) ≠ target p g u.1).card

theorem zero_iff (F : Formula d) (p : Fin d → Option Bool) (g : Bool) (s : State F) :
    defects F p g s = 0 ↔ Clamps F p g s := by
  have exactBits : defects F p g s = 0 ↔
      ∀ (u : Requested p) (k : Fin (2*order F+1)), s (address F (channel p u) (row (order F) k)) = target p g u := by
    simp [defects, Finset.filter_eq_empty_iff]
  rw [exactBits]
  constructor
  · intro fixed
    refine ⟨fixed (.inl false),fixed (.inl true),?_⟩
    intro i b h
    have mem : i ∈ specified p := by simp [specified,h]
    simpa [Fix,channel,target,h,variablePort] using fixed (.inr ⟨i,mem⟩)
  · rintro ⟨anchor,on,data⟩ (b|i)
    · cases b
      · exact anchor
      · exact on
    · have mem := (Finset.mem_filter.mp i.property).2
      cases pin : p i.val with
      | none => simp [pin] at mem
      | some b => simpa [target,channel,pin,variablePort,Fix] using data i.val b pin

noncomputable def score (F : Formula d) (p : Fin d → Option Bool) (g : Bool) (strength : ℝ) (s : State F) :=
  (energy F s : ℝ) + strength * (defects F p g s : ℝ)

theorem floor_le (F : Formula d) (s : State F) : floor F ≤ energy F s := by
  have := IsingImprovement.round_bound F s
  have := IsingGaugeDecision.floor_le F (IsingImprovement.decodeGauge F s)
  unfold floor
  omega

theorem score_lower (F : Formula d) (p : Fin d → Option Bool) (g : Bool) {strength : ℝ}
    (positive : 0 ≤ strength) (s : State F) : (floor F : ℝ) ≤ score F p g strength s :=
  (show (floor F : ℝ) ≤ energy F s by exact_mod_cast floor_le F s).trans
    (le_add_of_nonneg_right (mul_nonneg positive (Nat.cast_nonneg _)))

theorem model_attains (F : Formula d) (p : Fin d → Option Bool) (g : Bool) (strength : ℝ)
    (m : ParsimoniousCNF.Models F) (pins : Matches p m.val) : ∃ s, score F p g strength s = floor F := by
  have clamp := IsingPinnedClamps.clamp_model F p m pins
  cases g with
  | false =>
    exact ⟨IsingImprovement.modelState F m,by
      simp [score,(zero_iff ..).mpr clamp,IsingImprovement.model_energy]⟩
  | true =>
    have flipped : Clamps F p true (SpinFlip.flip (IsingImprovement.modelState F m)) :=
      IsingPinnedClamps.reverse_clamps F p false _ clamp
    refine ⟨SpinFlip.flip (IsingImprovement.modelState F m),?_⟩
    simp [score,(zero_iff ..).mpr flipped,IsingPinnedClamps.reverse_energy,IsingImprovement.model_energy]

theorem excluded (F : Formula d) (p : Fin d → Option Bool) (g : Bool) {strength : ℝ}
    (positive : 0 ≤ strength) (no : ¬ ∃ m : ParsimoniousCNF.Models F, Matches p m.val) (s : State F) :
    (floor F : ℝ) + min 2 strength ≤ score F p g strength s := by
  by_cases fixed : defects F p g s = 0
  · have lower : energy F (IsingImprovement.reference F) ≤ energy F s := by
      by_contra! better
      exact no ((IsingPinnedClamps.feasible_iff F p g).mp ⟨s,better,(zero_iff ..).mp fixed⟩)
    rw [IsingImprovement.reference_energy] at lower
    have bound : (floor F : ℝ)+2 ≤ energy F s := by exact_mod_cast lower
    simpa [score,fixed] using (add_le_add_left (min_le_left 2 strength) (floor F : ℝ)).trans bound
  · have penalty : (1 : ℝ) ≤ defects F p g s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr fixed
    have base : (floor F : ℝ) ≤ energy F s := by exact_mod_cast floor_le F s
    unfold score
    exact add_le_add base ((min_le_right 2 strength).trans (le_mul_of_one_le_right positive penalty))

/-- The detector may minimize a perturbed Hamiltonian and read it with error.
Half the certified band is available for all three error sources together. -/
theorem detector (F : Formula d) (p : Fin d → Option Bool) (g : Bool) {strength : ℝ}
    (positive : 0 < strength) (actual : State F → ℝ) (winner : State F)
    (reading drift slack meter : ℝ) (hs : 0 ≤ slack)
    (calibrated : ∀ s, |actual s-score F p g strength s| ≤ drift)
    (near : ∀ s, actual winner ≤ actual s+slack) (observed : |reading-actual winner| ≤ meter)
    (margin : drift+slack+meter < min 2 strength / 2) :
    reading < (floor F : ℝ)+min 2 strength / 2 ↔ ∃ m : ParsimoniousCNF.Models F, Matches p m.val := by
  constructor
  · intro low
    by_contra no
    have high := excluded F p g positive.le no winner
    linarith only [low,high,(abs_le.mp (calibrated winner)).1,(abs_le.mp observed).1,margin,hs]
  · rintro ⟨m,ok⟩
    obtain ⟨s,opt⟩ := model_attains F p g strength m ok
    linarith only [opt,(abs_le.mp (calibrated s)).2,near s,(abs_le.mp observed).2,margin]

end PhysicalPnp.IsingSoftWitnessPins
