import PhysicalPnp.TourSwitchPairedPrunedRaw

/-! Literal bit-level characterization of the pruned reader's domain.
The original file length and every surviving one-bit agree with the
canonical row-major template. -/
namespace PhysicalPnp.TourSwitchPairedPruned

open TourSwitchPaired (Size number word)

def ClearedFrom (raw template : Word) : Prop :=
  raw.length = template.length ∧ ∀ k < raw.length,
    raw[k]?.getD false = true → template[k]?.getD false = true

private theorem matrix_bit (raw : Word) (i j : Fin n) :
    TourSwitchParse.matrix n raw i j = raw[(finProdFinEquiv (i,j)).val]?.getD false := by
  change (raw.toArray[i.val*n+j.val]?).getD false = _
  rw [List.getElem?_toArray]
  have address : (finProdFinEquiv (i,j)).val = i.val*n+j.val := by
    change j.val+n*i.val = _
    ac_rfl
  rw [address]

theorem domain_at_iff (m : ℕ) (raw : Word) : DomainAt m raw ↔ ClearedFrom raw (word m) := by
  have size : (word m).length = Size m * Size m := TourSwitchWord.encode_length _
  have cell (i j : Fin (Size m)) :
      (word m)[(finProdFinEquiv (i,j)).val]?.getD false =
        TourSwitchPaired.matrix (number m).symm i j := by
    rw [←matrix_bit, word, TourSwitchWord.matrix_encode]
  constructor
  · rintro ⟨len, within⟩
    refine ⟨len.trans size.symm, ?_⟩
    intro k hk bit
    obtain ⟨⟨i,j⟩, eq⟩ := (@finProdFinEquiv (Size m) (Size m)).surjective
      ⟨k, hk.trans_eq len⟩
    have address : (finProdFinEquiv (i,j)).val = k := congrArg Fin.val eq
    rw [←address, cell]
    apply within i j
    rwa [matrix_bit, address]
  · rintro ⟨len, keeping⟩
    have hlen := len.trans size
    refine ⟨hlen, ?_⟩
    intro i j hit
    rw [←cell]
    apply keeping _ ((finProdFinEquiv (i,j)).isLt.trans_eq hlen.symm)
    rwa [←matrix_bit]

theorem outside_cleared (raw : Word) :
    read raw = .outside ↔ ¬ ∃ m, ClearedFrom raw (word m) := by
  rw [outside_iff]
  simp only [Domain, domain_at_iff]

end PhysicalPnp.TourSwitchPairedPruned
