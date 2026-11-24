import PhysicalPnp.GridWitnessOrderFiles
import PhysicalPnp.TourSwitchFullFrontier
import PhysicalPnp.TourSwitchOddRingRaw
import PhysicalPnp.IsingLocalHierarchy

/-! Two cofinal failures of compact representations measured in the original
file lengths. The first prices one particular color transfer on graph files.
The second applies to every exact binary-field factorization of the grid
verifier in any fixed reading order of its source variables. -/
namespace PhysicalPnp.OrderedWidthLimits

open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

private theorem grid_size (k : ℕ) (positive : 0<k) :
    (GridWitnessOrder.file k).length+1≤32*k^4 := by
  have bits : (k*k).size≤k*k := Nat.size_le.mpr Nat.lt_two_pow_self
  have size : 0<k*k := Nat.mul_pos positive positive
  have head : 2*(k*k).size+3≤5*(k*k) := by omega
  have edges : 6*k*(k-1)≤6*k*k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have cap := Nat.mul_le_mul head edges
  have form : (5*(k*k))*(6*k*k)=30*k^4 := by ring
  rw [form] at cap
  have nonzero : 0<k^4 := pow_pos positive _
  have bound := GridWitnessOrder.file_length k
  omega

/-- Every sufficiently large grid works, and the width bound holds even
for orders selected specifically for that one public formula. -/
theorem grid (C d : ℕ) : ∃ threshold,∀ k≥threshold,∀ order : Fin (k*k)≃GridWitnessOrder.Site k,
    C*((GridWitnessOrder.file k).length+1)^d <
      (GridWitnessOrder.nativeMatrix (GridWitnessOrder.midpoint order)).rank := by
  obtain ⟨N,big⟩ := Filter.eventually_atTop.mp (pow_dominates (C*(32*7^4)^d) (4*d))
  refine ⟨4*(N+1),?_⟩
  intro k hk order
  have near : k≤7*(k/4) := by omega
  have scaled := (grid_size k (by omega)).trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left near 4))
  have file : (GridWitnessOrder.file k).length+1≤(32*7^4)*(k/4)^4 := by
    simpa only [mul_pow,mul_assoc] using scaled
  calc C*((GridWitnessOrder.file k).length+1)^d ≤ C*((32*7^4)*(k/4)^4)^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left file _)
       _ = (C*(32*7^4)^d)*(k/4)^(4*d) := by rw [mul_pow,pow_mul,mul_assoc]
       _ < 2^(k/4) := big _ (by omega)
       _ ≤ _ := GridWitnessOrder.native_every_order order

/-- Arbitrary valid and invalid order proposals give the same exponentially
large color table on both graph outcomes. The separate branching reader
solves these words within its certified polynomial bound. -/
theorem circulants (C d : ℕ) : ∃ threshold,∀ m≥threshold,∀ yes (hint : Option (List ℕ)),
    let w:=TourSwitchFullFrontier.word m yes
    C*(w.length+1)^d < TourSwitchFrontier.dimensionAt hint (TourSwitchFullFrontier.count m) w := by
  obtain ⟨N,big⟩ := Filter.eventually_atTop.mp (pow_dominates (C*145^d) (2*d))
  refine ⟨N+1,?_⟩
  intro m hm yes hint
  let v:=TourSwitchFullFrontier.count m
  let w:=TourSwitchFullFrontier.word m yes
  have len : w.length=v*v := TourSwitchWord.encode_length _
  have small : v≤12*m := by dsimp [v,TourSwitchFullFrontier.count]; omega
  have file : w.length+1≤145*m^2 := by
    rw [len]
    have := Nat.mul_le_mul small small
    have hmpos : 0<m := by omega
    nlinarith [pow_pos hmpos 2]
  have wide : m≤v-1 := by dsimp [v,TourSwitchFullFrontier.count]; omega
  change C*(w.length+1)^d < TourSwitchFrontier.dimensionAt hint v w
  rw [TourSwitchFrontier.dimensionAt_pow,(TourSwitchFullFrontier.raw m yes hint).2]
  calc C*(w.length+1)^d ≤ C*(145*m^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left file _)
       _ = (C*145^d)*m^(2*d) := by rw [mul_pow,pow_mul,mul_assoc]
       _ < 2^m := big m (by omega)
       _ ≤ _ := Nat.pow_le_pow_right (by decide) wide

/-- On the connected odd rings even the smaller of the two public exponents
makes the hybrid's exponential parameter superpolynomial in the raw length.
The family-specific decision readout is correct on the same words. -/
theorem connected_hybrid (C d : ℕ) : ∃ threshold,∀ m≥threshold,∀ yes (hint : Option (List ℕ)),
    let w:=TourSwitchOddRing.word m yes
    C*(w.length+1)^d < 2^TourSwitchHybrid.exponent (TourSwitchHybrid.measureWith hint w).value ∧
      TourSwitchOddRing.read w=yes := by
  obtain ⟨N,big⟩ := Filter.eventually_atTop.mp (pow_dominates (C*2^d) (4*d))
  refine ⟨N,?_⟩
  intro m hm yes hint
  let s:=TourSwitchOddRing.side m
  have pos : 0<s := by dsimp [s,TourSwitchOddRing.side]; omega
  have len : (TourSwitchOddRing.word m yes).length+1≤2*s^4 := by
    rw [TourSwitchOddRing.word_length]
    change s^4+1≤2*s^4
    have bound := pow_pos pos 4
    omega
  refine ⟨?_,TourSwitchOddRing.read_word m yes⟩
  rw [TourSwitchOddRing.hybrid_exponent]
  calc C*((TourSwitchOddRing.word m yes).length+1)^d ≤ C*(2*s^4)^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)
       _ = (C*2^d)*s^(4*d) := by rw [mul_pow,pow_mul,mul_assoc]
       _ < 2^s := big _ (by dsimp [s,TourSwitchOddRing.side]; omega)

end PhysicalPnp.OrderedWidthLimits
