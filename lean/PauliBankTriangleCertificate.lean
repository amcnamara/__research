import PauliBankPackedNumbers

/-! Full real two-bank minorant and the twelve-qubit native soundness specialization. -/
namespace PauliBank

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem opposite_digits : numericalTest (-1) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem same_digits : numericalTest 1 = true := by decide

/-- The literal expectation at unequal signed biases, averaged under one common sign. -/
theorem two_bank_minorant (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    origin-slope*(x^2+y^2)/2 ≤ sharedCost x y :=
  full_square_of_triangles (cone_of_numerical 1 (Or.inl rfl) same_digits)
    (cone_of_numerical (-1) (Or.inr rfl) opposite_digits) x y hx hy

/-- The squared-bias (quartic) comparison and the folded-to-printed comparison are premises. -/
theorem twelve_qubit_native_margin {n : Nat} (weight x y : Fin n → ℝ)
    (hw : ∀ i, 0≤weight i) (mass : ∑ i, weight i = 1)
    (hx : ∀ i, |x i|≤1) (hy : ∀ i, |y i|≤1)
    (quartic : ∑ i, weight i*((x i^2+y i^2)/2) ≤ 4/(2:ℝ)^12)
    (nativeLoss : ℝ)
    (folded : (∑ i, weight i*sharedCost (x i) (y i)) - 1/(2:ℝ)^54 ≤ nativeLoss) :
    (3:ℝ)/32 + 2/10^6 < nativeLoss :=
  weighted_transfer weight x y hw mass
    (fun i => two_bank_minorant (x i) (y i) (hx i) (hy i)) quartic nativeLoss folded

#print axioms PauliBank.binomial_cost
#print axioms PauliBank.two_bank_minorant
#print axioms PauliBank.twelve_qubit_native_margin

end PauliBank
