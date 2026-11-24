import PhysicalPnp.DetectorPlacementLocality
import PhysicalPnp.DetectorPlacementNeighborhoodLinear

/-! The entropic obstruction persists when an update can change one fifth
as many sites as there are Boolean variables. These sites may be anywhere
in the installation, and the transition rule may use the public formula. -/
namespace PhysicalPnp.DetectorPlacement.Locality

open Std.Sat Cooling GibbsBarrier Neighborhood

private theorem small_region (k : ℕ) (dim : n=5*k) (T : Pattern n) :
    ((punctured T k).card:ℝ)/(2:ℝ)^n ≤ 2*(9/10:ℝ)^k := by
  have size : Fintype.card (Site n)=10*k+2 := by
    simp [Site,Fintype.card_sum,Fintype.card_prod,dim]
    omega
  have sub : (punctured T k).card≤(ball T k).card := Finset.card_le_card (Finset.erase_subset T _)
  rw [show (2:ℝ)^n=2^(5*k) from congrArg (fun j : ℕ=>(2:ℝ)^j) dim]
  apply le_trans _ (Neighborhood.linear_bound k T size)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast sub

theorem schedule_linear (F : CNF (Fin n)) (k : ℕ) (dim : n=5*k) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (ks : List (Kernel (Pattern n)))
    (localMoves : ∀K∈ks,bounded K k) (invariant : ∀K∈ks,stable F beta K) :
    scheduleHit F ks ≤ (ks.length:ℝ)*(2*(9/10:ℝ)^k) := by
  obtain ⟨T,one⟩ := Finset.card_eq_one.mp ((ground_size F).trans unique)
  apply (schedule_at F T one beta nonneg ks k localMoves invariant).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (small_region k dim T) (by positivity)

theorem linear_bound (F : CNF (Fin n)) (k : ℕ) (dim : n=5*k) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (K : Kernel (Pattern n)) (localMoves : bounded K k)
    (invariant : stable F beta K) (t : ℕ) :
    uniformHit F K t ≤ (t:ℝ)*(2*(9/10:ℝ)^k) := by
  obtain ⟨T,one⟩ := Finset.card_eq_one.mp ((ground_size F).trans unique)
  apply (gateway_at F T one beta nonneg K k localMoves invariant t).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (small_region k dim T) (by positivity)

end PhysicalPnp.DetectorPlacement.Locality
