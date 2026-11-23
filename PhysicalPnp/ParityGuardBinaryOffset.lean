import PhysicalPnp.ParityGuardBinary

/-! A separate bank of 2R unary guard measurements encodes the signed
constant term. The calibration now depends only on the number of slots
and on the common strength budget. -/
namespace PhysicalPnp.ParityGuardBinary

open CubicEncoding (sign)

abbrev FullSite (I : Type*) [Fintype I] (R : ℕ) := Site I R ⊕ Fin (2*R)

def fullStrength [Fintype I] (c₀ : ℤ) (c : I→ℤ) : FullSite I R→ℕ
  | .inl s => strength c s
  | .inr j => level ((R:ℤ)-c₀).toNat j

def fullOutcome [Fintype I] (q : I→Bool) (g : Bool) : FullSite I R→Bool
  | .inl s => outcome q g s
  | .inr _ => g

def rawEnergy [Fintype I] (R : ℕ) (c₀ : ℤ) (c : I→ℤ) (q : I→Bool) (g : Bool) :=
  ∑s : FullSite I R,(fullStrength c₀ c s:ℤ)*sign (fullOutcome q g s)

def calibration (I : Type*) [Fintype I] (R : ℕ) := pinCount I R+3*R

theorem full_count (I : Type*) [Fintype I] (R : ℕ) :
    Fintype.card (FullSite I R)=4*R*Fintype.card I+1+2*R := by
  change Fintype.card (Site I R ⊕ Fin (2*R))=_
  rw [Fintype.card_sum,site_count,Fintype.card_fin]

theorem full_binary [Fintype I] (c₀ : ℤ) (c : I→ℤ) (s : FullSite I R) : fullStrength c₀ c s=1 ∨ fullStrength c₀ c s=2 := by
  rcases s with s|j
  · exact binary_strength c s
  · by_cases h : j.val<((R:ℤ)-c₀).toNat <;> simp [fullStrength,level,h]

theorem offset_strength (R : ℕ) (c₀ : ℤ) (h : |c₀|≤R) :
    (∑j : Fin (2*R),(level ((R:ℤ)-c₀).toNat j:ℤ))=3*R-c₀ := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [levels _ _ (by omega),Int.toNat_of_nonneg (by omega)]
  push_cast; omega

theorem raw_split [Fintype I] (R : ℕ) (c₀ : ℤ) (c : I→ℤ) (h : |c₀|≤R) (q : I→Bool) (g : Bool) :
    rawEnergy R c₀ c q g=energy R 0 c q g+(3*(R:ℤ)-c₀)*sign g := by
  simp only [rawEnergy,Fintype.sum_sum_type,fullStrength,fullOutcome,energy,zero_add]
  rw [←Finset.sum_mul,offset_strength R c₀ h]

theorem calibrated_active [Fintype I] (R : ℕ) (c₀ : ℤ) (c : I→ℤ)
    (bounded₀ : |c₀|≤R) (bound : ∀i,|c i|≤R) (q : I→Bool) :
    rawEnergy R c₀ c q true+(calibration I R:ℤ)=source c₀ c q := by
  rw [raw_split R c₀ c bounded₀,active R 0 c bound]
  simp only [calibration,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,source,zero_add,show sign true=(-1:ℤ) from rfl]
  ring

theorem raw_gap [Fintype I] (R : ℕ) (c₀ : ℤ) (c : I→ℤ)
    (bounded₀ : |c₀|≤R) (bound : ∀i,|c i|≤R) (q : I→Bool) :
    rawEnergy R c₀ c q true+2≤rawEnergy R c₀ c q false := by
  simp only [raw_split R c₀ c bounded₀,show sign false=(1:ℤ) from rfl,show sign true=(-1:ℤ) from rfl]
  have h := inactive_gap R 0 c bound q
  have cmax := (abs_le.mp bounded₀).2
  linarith

end PhysicalPnp.ParityGuardBinary
