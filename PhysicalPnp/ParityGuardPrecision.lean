import PhysicalPnp.ClauseWalshTemplate

/-! Rational calibration of paired physical couplings. A shared offset on
both members of a pair cancels in the active guard sector. Differential
errors, and the reserve in the guard field, have distinct budgets. -/

namespace PhysicalPnp.ParityGuardPrecision

open scoped BigOperators

def spin (b : Bool) : ℚ := (CubicEncoding.sign b : ℤ)

@[simp] theorem spin_on : spin true = -1 := rfl
@[simp] theorem spin_off : spin false = 1 := rfl
@[simp] theorem spin_flip (b : Bool) : spin (!b) = -spin b := by cases b <;> decide

def signed [Fintype I] (a b : I→ℚ) (q : I→Bool) : ℚ :=
  ∑ i,(a i-b i)*spin (q i)

/-- Add the known field strength back to the meter, so that an active
guard contributes zero to the calibrated reading. -/
def observed [Fintype I] (field : ℚ) (a b : I→ℚ) (q : I→Bool) (g : Bool) : ℚ :=
  field*(1+spin g)+∑ i,(a i*spin (q i)+b i*spin (g ^^ q i))

theorem active [Fintype I] (field : ℚ) (a b : I→ℚ) (q : I→Bool) :
    observed field a b q true=signed a b q := by
  simp only [observed,signed,spin_on,Bool.true_xor,spin_flip,add_neg_cancel,mul_zero,zero_add]
  exact Finset.sum_congr rfl fun i _=>by ring

theorem inactive [Fintype I] (field : ℚ) (a b : I→ℚ) (q : I→Bool) :
    observed field a b q false=signed a b q+2*(field+∑ i,b i*spin (q i)) := by
  unfold observed signed
  simp only [spin_off,Bool.false_xor]
  have split : (∑ i,(a i*spin (q i)+b i*spin (q i))) =
      (∑ i,(a i-b i)*spin (q i))+2*(∑ i,b i*spin (q i)) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [split]
  ring

theorem field_lower [Fintype I] (b : I→ℚ) (q : I→Bool) :
    -(∑ i,|b i|) ≤ ∑ i,b i*spin (q i) := by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases h : q i <;> simp [h,neg_abs_le,le_abs_self]

theorem shared [Fintype I] (a b δ : I→ℚ) (q : I→Bool) :
    signed (fun i=>a i+δ i) (fun i=>b i+δ i) q=signed a b q := by
  simp [signed]

theorem differential [Fintype I] (a b da db : I→ℚ) (q : I→Bool) :
    |signed (fun i=>a i+da i) (fun i=>b i+db i) q-signed a b q|≤∑ i,|da i-db i| := by
  unfold signed
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [show (a i+da i-(b i+db i))*spin (q i)-(a i-b i)*spin (q i)=
      (da i-db i)*spin (q i) by ring,abs_mul]
  cases h : q i <;> simp [h]

/-- There are three unit guard pins per pair and one additional pin.
The nominal direct and guarded strengths are one or two. -/
def reserve (I : Type*) [Fintype I] : ℚ := 3*(Fintype.card I:ℚ)+1

theorem half_unit [Fintype I] (a b δ : I→ℚ)
    (ha : ∀i,1≤a i ∧ a i≤2) (hb : ∀i,1≤b i ∧ b i≤2) (small : ∀i,|δ i|≤1/2)
    (q : I→Bool) :
    (∀i,1/2≤a i+δ i ∧ 1/2≤b i+δ i) ∧
    observed (reserve I) (fun i=>a i+δ i) (fun i=>b i+δ i) q true=signed a b q ∧
    signed a b q+2≤observed (reserve I) (fun i=>a i+δ i) (fun i=>b i+δ i) q false := by
  have positive (i : I) : 1/2≤a i+δ i ∧ 1/2≤b i+δ i := by
    obtain ⟨lo,_⟩ := abs_le.mp (small i)
    constructor <;> linarith [(ha i).1,(hb i).1]
  refine ⟨positive,(active ..).trans (shared ..),?_⟩
  rw [inactive,shared]
  have cap : (∑ i,|b i+δ i|)≤3*(Fintype.card I:ℚ) := by
    calc _ ≤ ∑ _ : I,(3:ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          obtain ⟨_,hi⟩ := abs_le.mp (small i)
          rw [abs_of_nonneg (by linarith [(positive i).2] : 0≤b i+δ i)]
          linarith [(hb i).2]
      _ = _ := by simp [mul_comm]
  have low := field_lower (fun i=>b i+δ i) q
  unfold reserve
  linarith

end PhysicalPnp.ParityGuardPrecision
