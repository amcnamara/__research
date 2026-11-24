import PhysicalPnp.TourSwitchLaneIndex
import PhysicalPnp.TourSwitchLaneQuantum

/-! A bounded-error quantum tour channel is a quantum random access code on
the same Hilbert space. Binary effects may depend on the requested position.
No decoding experiment requires two measurements of the same preparation. -/
namespace PhysicalPnp.TourSwitchLaneIndex

open FixedSearchFingerprint (Effect mixedProbability)
open QuantumSearchMixedAdvice (Density)
open TourSwitchLaneChannel (LanePerm)
open TourSwitchLaneQuantum (other)
open private complement_mixed from PhysicalPnp.TourSwitchLaneQuantum

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Interpret each binary effect as the measurement outcome for bit one. -/
def Reads (ε : ℝ) (states : Bits m → Density J) (effects : Block m → Effect J) : Prop :=
  ∀ x j, let p1 := mixedProbability (effects j) (states x)
         1-ε ≤ if x j then p1 else 1-p1

def ReliableQuantum (m : ℕ) (ε : ℝ) (send : Word → Density J) (check : Word → Effect J) : Prop :=
  ∀ p r : LanePerm (3*(m+1)),
    let probability := mixedProbability (check (TourSwitchLaneChannel.half 1 r)) (send (TourSwitchLaneChannel.half 0 p))
    let tour := TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*(3*(m+1))) (TourSwitchLaneChannel.file p r))
    (tour → 1-ε≤probability) ∧ (¬tour → probability≤ε)

theorem quantum_random_access (m : ℕ) (ε : ℝ) (send : Word → Density J) (check : Word → Effect J)
    (good : ReliableQuantum m ε send check) :
    Reads ε (fun x : Bits m => send (TourSwitchLaneChannel.half 0 (sender x)))
      (fun j => other (check (TourSwitchLaneChannel.half 1 (suffix j)))) := by
  intro x j
  have h := random_access send (fun s word => mixedProbability (check word) s) ε good x j
  dsimp only at *
  rw [complement_mixed]
  cases bit : x j <;> simpa [bit] using h

end PhysicalPnp.TourSwitchLaneIndex
