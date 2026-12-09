import Std

namespace CompactMatchingDamage

/-- n₁ and n₂ count sites with respectively one and two disagreeing incidences. -/
def weight (n₁ n₂ : Nat) := 8 * n₁ + 12 * n₂

theorem rare_charge (empty n₁ n₂ : Nat) (h : empty ≤ n₁ + 2 * n₂) :
    6 * empty ≤ weight n₁ n₂ := by
  unfold weight
  omega

theorem pair_charge (n₁ n₂ : Nat) (h : 0 < n₁ + 2 * n₂) :
    8 ≤ weight n₁ n₂ := by
  unfold weight
  omega

theorem triple_charge (n₁ n₂ : Nat) (h : 4 ≤ n₁ + 2 * n₂) :
    24 ≤ weight n₁ n₂ := by
  unfold weight
  omega

/-- Apply count ownership after summing the disjoint rare and third-shore charges. -/
theorem deficiency_charge (d emptyRare emptyThird surplus rareCost thirdCost : Nat)
    (packing : d + emptyThird ≤ 2 * emptyRare + 3 * surplus)
    (rare : 6 * emptyRare ≤ rareCost) (third : 8 * surplus ≤ thirdCost) :
    8 * d ≤ 3 * (rareCost + thirdCost) := by omega

theorem two_damaged_sites (n₁ n₂ : Nat) (h : 2 ≤ n₁ + n₂) :
    16 ≤ weight n₁ n₂ := by
  unfold weight
  omega

end CompactMatchingDamage

#print axioms CompactMatchingDamage.rare_charge
#print axioms CompactMatchingDamage.pair_charge
#print axioms CompactMatchingDamage.triple_charge
#print axioms CompactMatchingDamage.deficiency_charge
#print axioms CompactMatchingDamage.two_damaged_sites
