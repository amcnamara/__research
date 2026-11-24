import PhysicalPnp.TourSwitchTranslationRawWork

/-! A single raw-length polynomial for the complete signed-layer reader.
The estimator gives a zero graph side to a nonsquare input. -/
namespace PhysicalPnp.TourSwitchTranslation

private theorem square_le (len : ℕ) : (TourSwitchWord.side len)^2≤len := by
  unfold TourSwitchWord.side
  cases found : TourSwitchWord.square len with
  | none => simp
  | some v => simpa [pow_two] using ((TourSwitchWord.square_iff len v).1 found).le

theorem raw_polynomial (w : Word) : (rawReport w).work≤2500*(w.length+1)^3 := by
  let len:=w.length
  let v:=TourSwitchWord.side len
  have budget : rawBudget len v≤13*(len+1)+300*(v+1)^5 := by
    unfold rawBudget shapeBudget chartCost solveBudget TourSwitchRawBranch.sideAllowance
    ring_nf
    omega
  have quadratic : (v+1)^2≤2*(len+1) := by
    have sq : v^2≤len := square_le len
    have offset : (v+1)^2≤2*(v^2+1) := by cases v <;> nlinarith
    omega
  have power : (v+1)^5≤8*(len+1)^3 := by
    calc (v+1)^5 ≤ (v+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
         _ = ((v+1)^2)^3 := by ring
         _ ≤ (2*(len+1))^3 := Nat.pow_le_pow_left quadratic 3
         _ = 8*(len+1)^3 := by ring
  have linear : len+1≤(len+1)^3 := by
    calc len+1 = (len+1)^1 := by simp
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact (rawReport_work w).trans (budget.trans (by change _≤2500*(len+1)^3; omega))

end PhysicalPnp.TourSwitchTranslation
