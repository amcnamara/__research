import PauliBankTriangleCertificate
import Mathlib.Data.Finset.Powerset

/-! From the four literal outcomes and the thirty printed OR rows to the two binomial laws. -/
namespace PauliBank

/-- For two fair truth bits their signed correlation determines the doubly false mass. -/
theorem critical_probability (ff ft tf tt x : ℝ)
    (total : ff+ft+tf+tt=1) (left : ff+ft=1/2) (right : ff+tf=1/2)
    (corr : ff-ft-tf+tt=x) : ff=(1+x)/4 := by linarith

abbrev Slot := Fin 15
abbrev CriticalSet := Finset Slot

def criticalSet (bits : Slot → Bool × Bool) : CriticalSet :=
  Finset.univ.filter fun j => !(bits j).1 && !(bits j).2

def literalLoss (pivot : Bool) (plus minus : Slot → Bool × Bool) : Nat :=
  (Finset.univ.filter fun j => !(pivot || (plus j).1 || (plus j).2)).card +
  (Finset.univ.filter fun j => !(!pivot || (minus j).1 || (minus j).2)).card

theorem optimized_literal_loss (plus minus : Slot → Bool × Bool) :
    min (literalLoss false plus minus) (literalLoss true plus minus) =
      min (criticalSet plus).card (criticalSet minus).card := by
  simp [literalLoss,criticalSet,Bool.not_or]

noncomputable def hitPatternMass (p : ℝ) (a : CriticalSet) : ℝ :=
  (∏ _ ∈ a, p) * (∏ _ ∈ (Finset.univ \ a), (1-p))

/-- Sum the product masses of all concrete hit records with exactly the given count. -/
theorem counted_bernoulli_records (p : ℝ) (i : Bin) :
    ∑ a ∈ (Finset.univ : CriticalSet).powersetCard i.val, hitPatternMass p a =
      countWeight p (1-p) i := by
  have constant (a : CriticalSet) (ha : a ∈ (Finset.univ : CriticalSet).powersetCard i.val) :
      hitPatternMass p a = p^i.val*(1-p)^(15-i.val) := by
    have size := (Finset.mem_powersetCard.mp ha).2
    simp [hitPatternMass,Finset.card_sdiff (Finset.subset_univ a),size]
  rw [Finset.sum_congr rfl constant,Finset.sum_const,Finset.card_powersetCard]
  simp [countWeight,nsmul_eq_mul,mul_assoc]

theorem common_pivot_sign (x y : ℝ) :
    (∑ b : Bool, bankCost (if b then -x else x) (if b then -y else y))/2 = sharedCost x y := by
  simp [Fintype.sum_bool,sharedCost,add_comm]

#print axioms PauliBank.optimized_literal_loss
#print axioms PauliBank.counted_bernoulli_records
end PauliBank
