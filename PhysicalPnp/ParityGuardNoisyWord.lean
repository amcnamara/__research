import PhysicalPnp.ParityGuardFixedWord
import PhysicalPnp.ParityGuardPaired

/-! Pair-specific shared shifts with calibrated unary pins preserve the SAT
ground levels on the length-fixed hardware with one extra pin per pair. -/

namespace PhysicalPnp.ParityGuardNoisyWord

open ClauseParityFixedInput (board spinCount clauses board_width board_length)
open ParityGuardFormula (Index key coefficients)
open ParityGuardBinaryFormula (radius)
open ParityGuardPrecision (spin)

abbrev Pairs (size : ℕ) := ParityGuardPaired.Pair (Index (spinCount size)) (radius (clauses size))

def reading (x : Word) (δ : Pairs x.length→ℚ) (g : Bool) (z : Fin (spinCount x.length)→Bool) :=
  ParityGuardPaired.reading (ClauseWalshTemplate.coefficient (board x) ∅) (coefficients (board x)) δ
    (fun i=>ClauseWalsh.parity (key _ i) z) g

private theorem signed (x : Word) (z : Fin (spinCount x.length)→Bool) :
    (ClauseWalshTemplate.coefficient (board x) ∅:ℚ)+
      (∑i,(coefficients (board x) i:ℚ)*spin (ClauseWalsh.parity (key _ i) z))=
      8*(EqualityChainCut.violations (board x) z:ℚ) := by
  have h := ParityGuardFormula.signed_exact (board x) (board_width x) z
  unfold ParityGuard.source at h
  unfold spin
  exact_mod_cast h

theorem active (x : Word) (δ : Pairs x.length→ℚ) (z : Fin (spinCount x.length)→Bool) :
    reading x δ true z=8*(EqualityChainCut.violations (board x) z:ℚ) := by
  rw [reading,ParityGuardPaired.active _ _ _ _ (ParityGuardBinaryFormula.bound_slot _ (board_width x)
    (board_length x).le),signed]

theorem inactive (x : Word) (δ : Pairs x.length→ℚ) (small : ∀p,|δ p|≤1/2)
    (z : Fin (spinCount x.length)→Bool) :
    8*(EqualityChainCut.violations (board x) z:ℚ)+2≤reading x δ false z := by
  rw [←signed]
  exact ParityGuardPaired.inactive _ _ _ _ (ParityGuardBinaryFormula.bound_const _ (board_width x)
    (board_length x).le) (ParityGuardBinaryFormula.bound_slot _ (board_width x) (board_length x).le) small

theorem decision_iff (x : Word) (δ : Pairs x.length→ℚ) (small : ∀p,|δ p|≤1/2) :
    HistoryCNF.BinarySAT x ↔ ∃g z,reading x δ g z < 4 := by
  rw [ClauseParityFixedInput.sat_iff]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨true,z,?_⟩
    rw [active,(EqualityChainCut.zero_violations ..).mpr h]
    norm_num
  · rintro ⟨g,z,h⟩
    refine ⟨z,(EqualityChainCut.zero_violations ..).mp ?_⟩
    by_contra nz
    have pos : (1:ℚ)≤(EqualityChainCut.violations (board x) z:ℚ) :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
    cases g
    · linarith [inactive x δ small z]
    · rw [active] at h
      linarith

end PhysicalPnp.ParityGuardNoisyWord
