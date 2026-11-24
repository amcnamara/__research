import PhysicalPnp.VerifierMaskRigidityUnion

/-! Count assignments on the names that occur. Full masks embed these models
in the physical fiber even though the larger partial-mask families overlap. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat
open VerifierMaskSlots (candidates mem_iff)
open SpectralRawFormula (pack extend restrict)

theorem models_le (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) :
    Fintype.card {s : Fin (pack F).names.length → Bool // (pack F).formula.eval s=true}≤
      Nat.card (VerifierProjectionLine.Fiber x true) := by
  let Models:={s : Fin (pack F).names.length → Bool // (pack F).formula.eval s=true}
  have model (s : Models) : F.eval (extend (pack F) s.val)=true := by
    rw [←HotReadout.violations_zero,SpectralRawFormula.extend_energy]
    exact (HotReadout.violations_zero _ _).mpr s.property
  let embed (s : Models) : (candidates x).toFinset := ⟨fullMask x (extend (pack F) s.val),
    List.mem_toFinset.mpr ((mem_iff _ _).mpr (fullMask_accepts x F parsed _ (model s)))⟩
  have inject : Function.Injective embed := by
    intro u v eq
    have agrees:=(fullMask_eq_iff x F parsed _ _).mp (congrArg Subtype.val eq)
    apply Subtype.ext
    rw [←SpectralRawFormula.restrict_extend F u.val,←SpectralRawFormula.restrict_extend F v.val]
    funext i
    exact agrees _ (List.get_mem _ i)
  have count:=Fintype.card_le_of_injective embed inject
  rw [Fintype.card_coe,List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _)] at count
  rw [VerifierMaskEntropy.card_fiber]
  exact count

/-- Repeating a forced positive literal leaves its only occurring variable
fixed and produces three accepting physical states. -/
theorem duplicate_control :
    let r : BinarySATRaw.Formula := [[([],true),([],true)]]
    (∀a : ℕ→Bool,(BinarySATRaw.meaning r).eval a=a 0) ∧
    Nat.card (VerifierProjectionLine.Fiber (BinarySATRaw.code r) true)=3 := by
  dsimp only
  constructor
  · intro a
    cases h : a 0 <;> simp [BinarySATRaw.meaning,BinarySATRaw.value,CNF.eval,CNF.Clause.eval,h]
  · rw [VerifierMaskEntropy.card_fiber]
    decide +kernel

/-- For x₀ ∨ x₁ the all-true assignment permits three masks and the two
single-true assignments permit one each. Their union still has only three. -/
theorem overlap_control :
    let r : BinarySATRaw.Formula := [[([],true),([true],true)]]
    (fixedMasks r (fun _=>true)).card=3 ∧
    (fixedMasks r (fun i=>decide (i=0))).card=1 ∧
    (fixedMasks r (fun i=>decide (i=1))).card=1 ∧
    Nat.card (VerifierProjectionLine.Fiber (BinarySATRaw.code r) true)=3 := by
  dsimp only
  simp only [fixed_count,VerifierMaskEntropy.card_fiber]
  decide +kernel

end PhysicalPnp.VerifierMaskRigidity
