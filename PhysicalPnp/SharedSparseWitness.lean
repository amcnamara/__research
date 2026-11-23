import PhysicalPnp.SharedHashDevice
import PhysicalPnp.SparseWitnessExperiments
import PhysicalPnp.IsingSoftWitnessPins

/-! The full sparse readout uses one augmented bond design and finite unary
fields. Incompatible settings can be run on separate copies of that design. -/

namespace PhysicalPnp.SharedSparseWitness

open Std.Sat
open PinHashSearch (Test modulus)

theorem all_words (V : Machine) (x : Word) (w t r : ℕ) (total : Thermal.TotalAt V x w t)
    (few : Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ r) (z : Word) :
    let d := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)
    let f := ParsimoniousCNF.verifierCNF V x w t
    z ∈ SparseWitnessExperiments.words V x w t total (SharedHashDevice.reply (p := modulus d r) f) ↔
      z.length ≤ w ∧ (V.run (V.initial x z) t).control = .halt true := by
  dsimp only
  have eq {d p : ℕ} [NeZero p] (f : CNF (Fin d)) :
      SharedHashDevice.reply (p := p) f = PhysicalHashQueries.reply f :=
    funext fun q => (SharedHashDevice.reply_eq f q).trans (PhysicalHashQueries.reply_eq f q).symm
  rw [eq]
  exact SparseWitnessExperiments.all_words V x w t r total few z

theorem finite_field_reading {p : ℕ} [NeZero p] (f : CNF (Fin d)) (q : Test d p) (g : Bool)
    {strength : ℝ} (positive : 0 < strength)
    (actual : IsingTwoTrackVerifier.State (SharedHashDevice.formula p f) → ℝ)
    (winner : IsingTwoTrackVerifier.State (SharedHashDevice.formula p f)) (reading drift slack meter : ℝ) :
    let device := SharedHashDevice.formula p f
    0 ≤ slack →
    (∀ s, |actual s-IsingSoftWitnessPins.score device (SharedHashDevice.pins q) g strength s| ≤ drift) →
    (∀ s, actual winner ≤ actual s+slack) → |reading-actual winner| ≤ meter →
    drift+slack+meter < min 2 strength / 2 →
    (reading < (IsingTwoTrackVerifier.floor device : ℝ) + min 2 strength / 2 ↔ SharedHashDevice.reply f q = true) := by
  dsimp only
  intro hs cal near seen margin
  exact (IsingSoftWitnessPins.detector _ _ g positive actual winner reading drift slack meter hs cal near seen margin).trans
    (IsingPinnedFeasibility.query_iff _ _).symm

end PhysicalPnp.SharedSparseWitness
