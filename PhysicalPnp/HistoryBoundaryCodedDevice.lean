import PhysicalPnp.HistoryBoundaryCodeNoise
import PhysicalPnp.HistoryBoundaryCodeArea
import PhysicalPnp.HistoryBoundaryFaultClasses

/-!
# A finite local device protected by a supplied binary code

The loader encodes each logical state into the chosen bank of ports. The
local rule restores a clean output from three damaged inputs. All subsets
of the bank are physical states, and every input length uses the same
loader, increasing gate and increasing readout.
-/

namespace PhysicalPnp.HistoryBoundaryCodedDevice

open HistoryBoundaryCodeCapacity (Cells faceCost)
open HistoryBoundaryCodeNoise (Distance Received transition)
open HistoryBoundaryOrderedLift (BitOrder)
open HistoryBoundaryFaultTolerant (Faults Trace Protected Physical faults_refl)
attribute [local instance] LocalDevice.finiteState

variable (D : LocalDevice) [DecidableEq D.State] {b e s : ℕ}
    (code : D.State → Cells b) (sep : Distance code e s)

def device : LocalDevice where
  State := Cells b
  load origin mark := code (D.load origin mark)
  tick := transition code s D.tick
  read := HistoryBoundaryCodeNoise.read code s D.read
  quiescent := (HistoryBoundaryCodeNoise.transition_received code sep D.tick _ _ _ _ _ _
    (faults_refl s e _) (faults_refl s e _) (faults_refl s e _)).trans (congrArg code D.quiescent)

def bitOrder : BitOrder (device D code sep) where
  Port := Fin b
  finite := inferInstance
  encode := Equiv.refl _
  gate := by
    intro l m r l' m' r' hl hm hr
    exact HistoryBoundaryCodeNoise.increasing_transition code s D.tick hl hm hr
  read := by
    intro x y sub yes
    exact HistoryBoundaryCodeNoise.upward_read code s D.read sub yes

@[simp] theorem ports : @Fintype.card (bitOrder D code sep).Port (bitOrder D code sep).finite = b :=
  Fintype.card_fin b

@[simp] theorem alphabet : Fintype.card (device D code sep).State = 2^b := by
  change Fintype.card (Finset (Fin b)) = 2^b
  simp

/-- A clean step returns the exact logical codeword at every site and time. -/
theorem ideal_state (start : ℤ → D.State) (t : ℕ) (i : ℤ) :
    evolve (device D code sep).tick (code ∘ start) t i = code (evolve D.tick start t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change transition code s D.tick _ _ _ = code (D.tick _ _ _)
    rw [ih, ih, ih]
    exact HistoryBoundaryCodeNoise.transition_received code sep D.tick _ _ _ _ _ _
      (faults_refl s e _) (faults_refl s e _) (faults_refl s e _)

/-- The physical paired loader applies the code to the original input and witness marks. -/
theorem load_pair (x w : Word) :
    Verification.loadPair (device D code sep) x w = code ∘ Verification.loadPair D x w := rfl

theorem paired_ideal (x w : Word) (t : ℕ) (i : ℤ) :
    (device D code sep).read
        (evolve (device D code sep).tick (Verification.loadPair (device D code sep) x w) t i) =
      D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  rw [load_pair, ideal_state]
  exact HistoryBoundaryCodeNoise.read_received code sep D.read _ _ (faults_refl s e _)

theorem output_eq (x : Word) (t : ℕ) : (device D code sep).output x t = D.output x t :=
  paired_ideal D code sep x [] t 0

theorem verifies_iff (L : Language) (w t : Polynomial ℕ) :
    HistoryBoundaryNative.Verifies L (device D code sep) w t ↔ HistoryBoundaryNative.Verifies L D w t := by
  simp only [HistoryBoundaryNative.Verifies, paired_ideal]

/-- After loading and after every refresh all ports together may sustain s losses and e additions. -/
theorem trace_state (start : ℤ → D.State) (states : ℕ → ℤ → (device D code sep).State)
    (run : Trace (Faults s e) (device D code sep).tick (code ∘ start) states) (t : ℕ) (i : ℤ) :
    Received e s (code (evolve D.tick start t i)) (states t i) :=
  HistoryBoundaryCodeNoise.tracks code sep D.tick start states ⟨run.initial, run.refresh⟩ t i

theorem paired_verdict (x w : Word) (states : ℕ → ℤ → (device D code sep).State)
    (run : Trace (Faults s e) (device D code sep).tick (Verification.loadPair (device D code sep) x w) states)
    (t : ℕ) (i : ℤ) :
    (device D code sep).read (states t i) = D.read (evolve D.tick (Verification.loadPair D x w) t i) :=
  HistoryBoundaryCodeNoise.read_received code sep D.read _ _ (trace_state D code sep _ states run t i)

theorem protection :
    @Protected (device D code sep) (bitOrder D code sep) (inferInstanceAs (DecidableEq (Fin b))) s e := by
  intro x w states run t i
  exact (paired_verdict D code sep x w states run t i).trans (paired_ideal D code sep x w t i).symm

end PhysicalPnp.HistoryBoundaryCodedDevice
