import PauliSocketTiltLaw

namespace PauliSocket
open PauliBank

abbrev LiteralBank := Slot → Bool × Bool

def equalSlots (bits : LiteralBank) := Finset.univ.filter fun i => (bits i).1 = (bits i).2
def falseBits (bits : LiteralBank) := ∑ i, ((! (bits i).1).toNat + (! (bits i).2).toNat)

private theorem bank_counts (bits : LiteralBank) :
    falseBits bits + (equalSlots bits).card = 15 + 2*(criticalSet bits).card := by
  simp only [falseBits,equalSlots,criticalSet,Finset.card_filter,←Finset.sum_add_distrib,
    Finset.mul_sum]
  have term (i : Slot) :
      ((! (bits i).1).toNat+(! (bits i).2).toNat+
      (if (bits i).1 = (bits i).2 then 1 else 0)) =
      1 + 2*(if (!(bits i).1 && !(bits i).2)=true then 1 else 0) := by
    cases (bits i).1 <;> cases (bits i).2 <;> decide
  simp only [term,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]

/-- Both exponents in the scalar price, evaluated on an arbitrary full thirty-row record. -/
theorem literal_tilt_exponents (plus minus : LiteralBank) :
    min (literalLoss false plus minus) (literalLoss true plus minus) =
       min (criticalSet plus).card (criticalSet minus).card ∧
    falseBits plus + falseBits minus =
       falseCount (equalSlots plus).card (equalSlots minus).card
         (criticalSet plus).card (criticalSet minus).card := by
  refine ⟨optimized_literal_loss _ _,?_⟩
  have h (b : LiteralBank) : (equalSlots b).card≤15 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => (b i).1=(b i).2)
  have h1 := bank_counts plus
  have h2 := bank_counts minus
  have b1 := h plus
  have b2 := h minus
  unfold falseCount
  omega

/-- Every choice of the i doubly false pairs amongst m equal pairs has the same orientation
mass. The remaining mixed pairs contribute one false bit in either orientation. -/
theorem count_fair_orientations (m i : Nat) :
    ∑ _a ∈ (Finset.univ : Finset (Fin m)).powersetCard i, (1:ℝ)/2^m =
      (m.choose i:ℝ)/2^m := by
  simp [Finset.card_powersetCard,nsmul_eq_mul,div_eq_mul_inv]

theorem shared_tilt_sign (x y : ℝ) :
    (∑ b : Bool, bank trueCell (if b then -x else x) (if b then -y else y))/2=tilt x y := by
  simp [Fintype.sum_bool,tilt,shared,add_comm]

#print axioms PauliSocket.literal_tilt_exponents
end PauliSocket
