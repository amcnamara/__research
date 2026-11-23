import PhysicalPnp.WitnessFilters
import PhysicalPnp.MomentDegree
import PhysicalPnp.MomentMask

/-! Uniform bounded-order parity measurements on the actual accepting words of a verifier. -/

namespace PhysicalPnp.SparseVerifier

open SparseMoments WitnessIsolation

/-- Use the explicit end marker to include every shorter certificate once. -/
def accepted (V : Machine) (x : Word) (w t : ℕ) : Finset (Bits (w+1)) :=
  (WitnessFilters.witnesses V x w t).map ⟨asBits,fun _ _ h => by simpa using congrArg fromBits h⟩

@[simp] theorem count (V : Machine) (x : Word) (w t : ℕ) :
    (accepted V x w t).card = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  simp [accepted,WitnessFilters.witness_count]

theorem nonempty (V : Machine) (x : Word) (w t : ℕ) :
    (accepted V x w t).Nonempty ↔ Thermal.Accepts V x w t := by
  simpa only [accepted, Finset.map_nonempty] using WitnessFilters.witnesses_nonempty V x w t

/-- All masks depend only on the width and the promised number of accepting words. -/
theorem decision (V : Machine) (x : Word) (w t r : ℕ)
    (few : Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ r) :
    ParityQueries.verdict (ParityQueries.scanMasks (bank (w+1) r)) (accepted V x w t) = true ↔
      Thermal.Accepts V x w t :=
  (reader_correct (accepted V x w t) (by simpa using few)).trans (nonempty V x w t)

theorem reporter (V : Machine) (x : Word) (w t r : ℕ) (yes : Thermal.Accepts V x w t)
    (few : Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ r) :
    ∃ (j : Fin r) (k : Fin ((w+1)*r+1)) (order : ℕ) (p : CubicEncoding.Phase (Fin (w+1))),
      2^order ≤ r ∧ CubicEncoding.degreeLE p order ∧
      mask (w+1) j k = Finset.univ.filter (fun a => CubicEncoding.eval p a) ∧
      ParityQueries.reply (accepted V x w t) (mask (w+1) j k) = true :=
  MomentDegree.sparse_low_order _ (by simpa using few) ((nonempty V x w t).mpr yes)

end PhysicalPnp.SparseVerifier
