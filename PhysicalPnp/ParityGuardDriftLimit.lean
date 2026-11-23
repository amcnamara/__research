import PhysicalPnp.ParityGuardPaired

/-! Sharp loss of a single programmed preference when errors on opposite
members of a pair can differ. There are R direct and R guarded records.
Every record is present in both calibration models. -/

namespace PhysicalPnp.ParityGuardDriftLimit

open ParityGuardPrecision (signed spin)

def gain (da db : Fin R→ℚ) : ℚ := 1+∑i,(da i-db i)

def response (da db : Fin R→ℚ) (q : Bool) : ℚ :=
  signed (fun i=>(ParityGuardBinary.level 1 i:ℚ)+da i) (fun i=>1+db i) (fun _=>q)

theorem response_eq (hR : 0<R) (da db : Fin R→ℚ) (q : Bool) :
    response da db q=gain da db*spin q := by
  have baseline : (∑i : Fin R,(ParityGuardBinary.level 1 i:ℚ))=(R:ℚ)+1 := by
    exact_mod_cast ParityGuardBinary.levels 1 R hR
  unfold response signed gain
  rw [←Finset.sum_mul]
  congr 1
  simp only [show ∀ i : Fin R,(ParityGuardBinary.level 1 i:ℚ)+da i-(1+db i)=
    ((ParityGuardBinary.level 1 i:ℚ)-1)+(da i-db i) from fun i=>by ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,baseline]
  simp

theorem drift_bound (da db : Fin R→ℚ) (ε : ℚ) (cap : ∀j,|da j|≤ε ∧ |db j|≤ε) :
    |gain da db-1|≤2*R*ε := by
  rw [gain,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ j,|da j-db j|) ≤ ∑ _ : Fin R,(2*ε) := by
         apply Finset.sum_le_sum
         intro j _
         obtain ⟨al,ar⟩ := abs_le.mp (cap j).1
         obtain ⟨bl,br⟩ := abs_le.mp (cap j).2
         exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp; ring

theorem uniform (R : ℕ) (ε : ℚ) : gain (fun _ : Fin R=>-ε) (fun _=>ε)=1-2*R*ε := by
  simp [gain]
  ring

/-- The preferred observable is uniquely true exactly while its net
coefficient is positive. Independent errors can erase that preference
at, and only at, a specified total error budget. -/
theorem can_erase (R : ℕ) (hR : 0<R) (ε : ℚ) (nonneg : 0≤ε) :
    (∃ da db : Fin R→ℚ,(∀j,|da j|≤ε ∧ |db j|≤ε) ∧ response da db false≤response da db true) ↔
      1≤2*R*ε := by
  constructor
  · rintro ⟨da,db,cap,order⟩
    have h := (abs_le.mp (drift_bound da db ε cap)).1
    simp only [response_eq hR,ParityGuardPrecision.spin_off,ParityGuardPrecision.spin_on,mul_one,mul_neg_one] at order
    linarith
  · intro enough
    refine ⟨fun _=>-ε,fun _=>ε,fun _=>by simp [abs_of_nonneg nonneg],?_⟩
    simp only [response_eq hR,uniform,ParityGuardPrecision.spin_off,ParityGuardPrecision.spin_on,mul_one,mul_neg_one]
    linarith

theorem hundred (ε : ℚ) (nonneg : 0≤ε) :
    (∃ da db : Fin 100→ℚ,(∀j,|da j|≤ε ∧ |db j|≤ε) ∧ response da db false≤response da db true) ↔
      1/200≤ε := by
  rw [can_erase 100 (by decide) ε nonneg]
  norm_num
  constructor <;> intro h <;> linarith

end PhysicalPnp.ParityGuardDriftLimit
