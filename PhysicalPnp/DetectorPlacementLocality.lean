import PhysicalPnp.DetectorPlacementInitial
import PhysicalPnp.DetectorPlacementGateway
import PhysicalPnp.DetectorPlacementNeighborhood

/-! Local Gibbs-preserving updates of any fixed radius face a counting
barrier independent of temperature. A move to a unique perfect layout comes
from a small set of other layouts, each no heavier than one starting point
before the uniform initial ensemble is normalized. -/
namespace PhysicalPnp.DetectorPlacement.Locality

open Std.Sat Cooling GibbsBarrier Neighborhood
open scoped BigOperators

def bounded (K : Kernel (Pattern n)) (r : ℕ) : Prop :=
  ∀ S T,0<K.prob S T → distance S T≤r

private theorem boundary_count (z : Pattern n) (r : ℕ) :
    (punctured z r).card ≤ (2*n+3)^r := by
  apply (Finset.card_le_card (Finset.erase_subset z (ball z r))).trans
  simpa [Site,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm,Nat.add_assoc] using ball_bound z r

noncomputable def scheduleHit (F : CNF (Fin n)) (ks : List (Kernel (Pattern n))) :=
  mass (start n) (DetectorPlacementGateway.scheduled (fun S=>S∈ground F) ks)

/-- Different kernels may be chosen for different steps. They must all
subpreserve the same Gibbs weights and obey the stated update radius. -/
theorem schedule_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (ks : List (Kernel (Pattern n))) (r : ℕ)
    (localMoves : ∀K∈ks,bounded K r) (invariant : ∀K∈ks,stable F beta K) :
    scheduleHit F ks ≤ (ks.length:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  let B := punctured z r
  have cut (K) (inList : K∈ks) : DetectorPlacementGateway.Boundary K (fun S=>S∈ground F) B := by
    intro S T notGoal target hop
    have atZ : T=z := Finset.mem_singleton.mp (one ▸ target)
    subst T
    have ne : S≠z := fun eq=>notGoal (by simp [one,eq])
    exact Finset.mem_erase.mpr ⟨ne,(mem_ball ..).mpr (localMoves _ inList _ _ hop)⟩
  let q := factor F beta
  let C := 1/((2:ℝ)^n*q)
  have pos : 0<q := Real.exp_pos _
  have constant : 0≤C := by dsimp [C]; positivity
  have measure := DetectorPlacementGateway.schedule_boundary (weight F beta) (start n) C constant
    (nonnegative_weight F beta) (warm F beta) (fun S=>S∈ground F) (zero_start F) B ks invariant cut
  have sum := Finset.sum_le_sum (s:=B) (g:=fun _=>q) (fun S mem=>weight_bound F beta nonneg S (by
    rw [one,Finset.mem_singleton]
    exact (Finset.mem_erase.mp mem).1))
  have bound : (∑ S ∈ B,weight F beta S) ≤ (B.card:ℝ)*q := by simpa using sum
  calc
    scheduleHit F ks ≤ ks.length*C*∑ S ∈ B,weight F beta S := measure
    _ ≤ ks.length*C*((B.card:ℝ)*q) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by dsimp [C,B]; field_simp; ring

theorem gateway_at (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (K : Kernel (Pattern n)) (r : ℕ)
    (localMoves : bounded K r) (invariant : stable F beta K) (t : ℕ) :
    uniformHit F K t ≤ (t:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  have same (J) (h : J∈List.replicate t K) : J=K := (List.mem_replicate.mp h).2
  simpa only [scheduleHit,DetectorPlacementGateway.fixed,start_mass,List.length_replicate,uniformHit] using
    schedule_at F z one beta nonneg (List.replicate t K) r (fun J h=>same J h ▸ localMoves)
      (fun J h=>same J h ▸ invariant)

theorem neighbor_bound (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (K : Kernel (Pattern n)) (r : ℕ)
    (localMoves : bounded K r) (invariant : stable F beta K) (t : ℕ) :
    uniformHit F K t ≤ (t:ℝ)*(2*n+3:ℕ)^r/(2:ℝ)^n := by
  obtain ⟨z,one⟩ := Finset.card_eq_one.mp ((ground_size F).trans unique)
  apply (gateway_at F z one beta nonneg K r localMoves invariant t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast boundary_count z r

/-- Coarse version retaining a polynomial in the arbitrary neighborhood radius. -/
theorem gateway_bound (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (K : Kernel (Pattern n)) (r : ℕ)
    (localMoves : bounded K r) (invariant : stable F beta K) (t : ℕ) :
    uniformHit F K t ≤ (t:ℝ)*((r+1)*(2*n+3)^r : ℕ)/(2:ℝ)^n := by
  apply (neighbor_bound F unique beta nonneg K r localMoves invariant t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (Nat.le_mul_of_pos_left ((2*n+3)^r) (Nat.succ_pos r))

theorem one_site (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (t : ℕ) :
    Kinetics.randomStart F beta t ≤ (t:ℝ)*(2*n+3:ℕ)/(2:ℝ)^n := by
  have loc : bounded (Kinetics.chain F beta) 1 := fun _ _ h=>Neighborhood.chain_support _ _ _ h
  simpa only [pow_one] using neighbor_bound F unique beta nonneg _ 1 loc (actual_stable F beta) t

end PhysicalPnp.DetectorPlacement.Locality
