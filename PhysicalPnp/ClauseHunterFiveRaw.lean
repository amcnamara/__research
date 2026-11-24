import PhysicalPnp.ClauseHunterFive

/-! The positive numerical Hunter certificate produces a mask accepted by the
original binary verifier on the complete five-variable spelling. -/
namespace PhysicalPnp.ClauseHunter
private def digitCount (i : Fin 5) := if i.val=0 then 0 else if i.val=1 then 1 else if i.val<4 then 2 else 3
private theorem digits (i : Fin 5) : SerializedCNFSize.digits i.val=digitCount i := by
  have lg (x h : ℕ) (pos : 0<x) (lo : 2^h≤x) (hi : x<2^(h+1)) : x.log2=h :=
    Nat.le_antisymm (by have := (Nat.log2_lt (by omega : x≠0)).2 hi; omega)
      ((Nat.le_log2 (by omega)).2 lo)
  have h1 := lg 1 0 (by decide) (by decide) (by decide)
  have h2 := lg 2 1 (by decide) (by decide) (by decide)
  have h3 := lg 3 1 (by decide) (by decide) (by decide)
  have h4 := lg 4 2 (by decide) (by decide) (by decide)
  fin_cases i <;> first | rfl | (change (if _ then 0 else Nat.log2 _+1)=_; simp_all [digitCount])
theorem five_bits : fiveWord.length=975 := by
  rw [fiveWord,SerializedCNFSize.exact_size]
  simp only [SerializedCNFSize.length,SerializedCNFSize.body,digits]
  decide +kernel

/-- Dense packing keeps all five public indices in their original order. -/
def fiveSource : SpectralRawFormula.Packed := ⟨[0,1,2,3,4],five⟩

set_option maxRecDepth 12000 in
theorem five_parse : SpectralRawFormula.parse fiveWord=some fiveSource := by
  rw [fiveWord,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  rfl

private theorem emitted (w : Word) (p : SpectralRawFormula.Packed)
    (v : ClauseFrontierAffine.Data p.names.length) (parsed : SpectralRawFormula.parse w=some p)
    (found : candidate p.formula=some v) :
    raw w=some (TourSwitchClauseRouter.nativeMask w p v.get) := by
  simp [raw,parsed,found]

theorem five_raw : ∃out, raw fiveWord=some out ∧ BinarySATVerifier.accepts fiveWord out=true := by
  obtain ⟨v,found,_⟩ := five_candidate
  have hit := emitted fiveWord fiveSource v five_parse found
  exact ⟨_,hit,raw_checked _ _ hit⟩

end PhysicalPnp.ClauseHunter
