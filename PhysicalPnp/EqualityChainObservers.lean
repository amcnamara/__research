import PhysicalPnp.EqualityChainNative
import PhysicalPnp.WarmAdaptivePatches
import PhysicalPnp.WarmOutputSectorsControls
import PhysicalPnp.SerializedCNFSize

/-! Compare the identical promised raw pair under three input interfaces.
The native head can read the word. The adaptive instrument has fresh
equilibrium samples of all patch spins, with supported public reweightings. -/

namespace PhysicalPnp.EqualityChainObservers

open WarmEqualityChain (formula)
open IsingTwoTrackVerifier (order)
open WarmOutputSectors (signs)
open WarmAdaptivePatches (Test accept relabel)
open EqualityChainCut (raw)

def Works (n t : ℕ) : Prop :=
  ∃ test : Test (order (formula n true)) t,
    accept (relabel (WarmEqualityChain.layout n false true).1 (signs (formula n false))) test ≤ 1/3 ∧
      2/3 ≤ accept (signs (formula n true)) test

theorem preparations (n t : ℕ) (works : Works n t) : 2^(raw n true).length ≤ 18*t := by
  obtain ⟨test,no,yes⟩ := works
  have need := WarmAdaptivePatches.trials_required (WarmOutputSectors.order_pos (formula n true))
    (signs (formula n true)) _ test yes no
  have size := WarmOutputSectors.binary_length_le_order (formula n true)
  exact (Nat.pow_le_pow_right (by decide : 0<2) size).trans need

private def width (i : Fin 11) := if i.val=0 then 0 else if i.val<2 then 1 else
  if i.val<4 then 2 else if i.val<8 then 3 else 4

private theorem width_correct (i : Fin 11) : SerializedCNFSize.digits i.val = width i := by
  rw [← SerializedCNFSize.digits_spec,Nat.size_eq_bits_len]
  have upper : ∀ j : Fin 11, j.val < 2^(width j) := by decide
  have lower : ∀ j : Fin 11, width j=0 ∨ 2^(width j-1) ≤ j.val := by decide
  refine le_antisymm (Nat.size_le.mpr (upper i)) ?_
  rcases lower i with zero|pos
  · simp [zero]
  · cases h : width i with
    | zero => omega
    | succ n => exact Nat.lt_size.mpr (by simpa [h] using pos)

private theorem binary_length (b : Bool) : (raw 10 b).length=395 := by
  rw [raw,SerializedCNFSize.exact_size]
  simp only [SerializedCNFSize.length,SerializedCNFSize.body,width_correct]
  cases b <;> decide

set_option exponentiation.threshold 512 in
/-- Ten equality links on eleven Boolean variables. Both serialized formulas
have 395 bits. The native minimum is eight transitions. -/
theorem ten_links (t : ℕ) :
    (raw 10 false).length=395 ∧ (raw 10 true).length=395 ∧
    ((∃ M : Machine, ∀ b : Bool, (M.run (M.initial (raw 10 b) []) t).control=.halt b) ↔ 8≤t) ∧
    (Works 10 t → 10^117<t) := by
  refine ⟨binary_length false,binary_length true,EqualityChainNative.pair_time 10 t,?_⟩
  intro h
  have need := preparations 10 t h
  rw [binary_length] at need
  have arithmetic : 18*10^117 < (2:ℕ)^395 := by decide
  omega

end PhysicalPnp.EqualityChainObservers
