import PhysicalPnp.OracleCantorShots
import PhysicalPnp.PaddedOraclePhysicalTransfer

/-! Knowing an exact probability mathematically identifies the memory.
No positive additive tolerance allows an arbitrary common postprocessor
to recover the relative class comparison on all memories. -/
namespace PhysicalPnp.OracleCantorCode

open OraclePhysical (Oracle)
open PaddedOracle (EqualClasses Targets)

/-- Set-theoretic classification with an ideal exact-real input. -/
theorem exact_property (P : Oracle → Prop) :
    ∃ interpretation : ℝ → Prop, ∀ a, interpretation (signal a) ↔ P a := by
  refine ⟨fun y => ∃ b, signal b = y ∧ P b,fun a => ⟨?_,fun ha => ⟨a,rfl,ha⟩⟩⟩
  rintro ⟨b,h,pb⟩
  exact signal_injective h ▸ pb

/-- The two programs agree on the stipulated prefix. Their exact real
signals differ, but the same reported number is within ε of both. -/
theorem common_reading (base : Oracle) (prior : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∃ (a b : Oracle) (y : ℝ), Targets a b ∧
      (∀ w : Word, w.length≤prior → a w=base w ∧ b w=base w) ∧
      signal a ≠ signal b ∧ |signal a-y| < ε ∧ |signal b-y| < ε := by
  obtain ⟨k,small⟩ : ∃ k : ℕ, (1/3:ℝ)^k < ε := exists_pow_lt_of_lt_one pos (by norm_num)
  let B := max prior k
  obtain ⟨a,b,left,right,_,target⟩ := PaddedOracle.targets_extending base B
  have same : ∀ w : Word, w.length≤B → a w=b w := fun w h => (left w h).trans (right w h).symm
  have count : k ≤ 2^(B+1)-1 := by
    have stronger : B+1 ≤ 2^(B+1)-1 := by have h : B+1 < 2^(B+1) := Nat.lt_two_pow_self; omega
    exact (le_max_right prior k).trans ((Nat.le_succ B).trans stronger)
  have near := (common_lengths a b B same).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) count)
  have separate : a ≠ b := fun eq => target.relative.2 (eq ▸ target.relative.1)
  refine ⟨a,b,signal b,target,fun w h => ⟨left w (h.trans (le_max_left ..)),right w (h.trans (le_max_left ..))⟩,
    fun h => separate (signal_injective h),near.trans_lt small,?_⟩
  simpa only [sub_self,abs_zero] using pos

theorem no_tolerant_interpretation (ε : ℝ) (pos : 0<ε) :
    ¬ ∃ meaning : ℝ → Prop, ∀ a y, |signal a-y| < ε → (meaning y ↔ EqualClasses a) := by
  rintro ⟨meaning,correct⟩
  obtain ⟨a,b,y,targets,_,_,left,right⟩ := common_reading (fun _ => false) 0 ε pos
  exact targets.relative.2 ((correct b y right).mp ((correct a y left).mpr targets.relative.1))

end PhysicalPnp.OracleCantorCode
