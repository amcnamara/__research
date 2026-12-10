import Std

namespace BoundedVacancyCensus

/-- Exactly k-j known ones implement threshold j with a single strict majority on 2k-1 arguments. -/
theorem physical_padding (k j votes : Nat) (lower : 1 ≤ j) (upper : j ≤ k) :
    2*k-1 < 2*(votes+(k-j)) ↔ j ≤ votes := by omega

/-- After clearing 4D, a product of replica biases between zero and its cap has this centered error. -/
theorem parity_coin_radius (product cap perturbation error : Int) (lo : 0 ≤ product) (hi : product ≤ cap)
    (coldLo : -error ≤ perturbation) (coldHi : perturbation ≤ error) :
    -(cap+error) ≤ 2*product-cap+perturbation ∧
      2*product-cap+perturbation ≤ cap+error := by omega

/-- The same three physical parities, including one fixed zero, distinguish the two marked choices
even after an additive quarter error and a cold-tail error of one ten-thousandth. -/
theorem separated_raw_majorities :
    8*10000*4096 > (5*10000+2*10000+8)*4225 ∧
      8*10000*1089 < (5*10000-2*10000-8)*4225 := by decide

#print axioms physical_padding
#print axioms parity_coin_radius
#print axioms separated_raw_majorities
end BoundedVacancyCensus
