import PhysicalPnp.DetectorPlacementLocality

/-! One explicitly granted operation draws an entire layout from the exact
Gibbs law. Its update count can be compared with bounded-radius dynamics.
The construction assigns no computational cost to producing this draw. -/
namespace PhysicalPnp.DetectorPlacement

open Std.Sat GibbsBarrier
open scoped BigOperators symmDiff

noncomputable section

/-- Discard the old layout and draw a new one from the same public
finite-temperature law, including when the old layout was infeasible. -/
def refresh (F : CNF (Fin n)) (β : ℝ) : Kernel (Pattern n) where
  prob _ := Balance.equilibrium F β
  nonneg _ := Balance.equilibrium_nonneg F β
  total _ := Balance.equilibrium_total F β

namespace Refresh

theorem stationary (F : CNF (Fin n)) (β : ℝ) (T : Pattern n) :
    (∑S,Locality.weight F β S*(refresh F β).prob S T)=Locality.weight F β T := by
  apply Balance.stationary_of_balance
  intro a b
  simp only [refresh,Locality.weight,Balance.equilibrium,Balance.probability]
  ring

theorem stable (F : CNF (Fin n)) (β : ℝ) : Locality.stable F β (refresh F β) :=
  fun T=>(stationary F β T).le

/-- The same transition row works from every non-ground starting layout. -/
theorem one_hit (F : CNF (Fin n)) (β : ℝ) (S : Pattern n) (out : S∉Cooling.ground F) :
    hit (refresh F β) (fun T=>T∈Cooling.ground F) 1 S=Cooling.success F (Cooling.factor F β) := by
  rw [hit,if_neg out]
  simp only [average,refresh,hit,mark,mul_ite,mul_one,mul_zero,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Balance.ground_probability]

theorem uniform_hit (F : CNF (Fin n)) (β : ℝ) :
    Locality.uniformHit F (refresh F β) 1=Cooling.success F (Cooling.factor F β) := by
  rw [Locality.uniformHit,←Locality.start_mass n (hit (refresh F β) (fun T=>T∈Cooling.ground F) 1)]
  calc
    _ = mass (Locality.start n) (fun _=>Cooling.success F (Cooling.factor F β)) := by
      apply Finset.sum_congr rfl; intro S _
      by_cases h : S∈Cooling.ground F
      · simp [Locality.zero_start F S h]
      · rw [one_hit F β S h]
    _ = _ := by rw [mass,←Finset.sum_mul,(Locality.distribution n).2,one_mul]

/-- The raw temperature certificate suffices after one full-layout draw on
every satisfiable parsed file, including files with a single optimal layout. -/
theorem raw_half (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (yes : 0<(ClauseFrontierForest.models p.formula).card) (β : ℝ)
    (cold : (4*(w.length:ℝ)+2)*((2*w.length+2)*Real.log 2)≤β) :
    1/2≤Locality.uniformHit p.formula (refresh p.formula β) 1 := by
  rw [uniform_hit]
  exact Cooling.raw_sufficient w p parsed yes β cold

private theorem site_count (n : ℕ) : Fintype.card (Site n)=2*n+2 := by
  simp [Site,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

/-- Flipping the occupancy of every single site in a spare layout preserves
its installation budget. This maximal jump has strictly positive probability
at each finite inverse temperature. -/
theorem opposite (F : CNF (Fin n)) (β : ℝ) (x : Fin n→Bool) :
    0<(refresh F β).prob (spare x) (spare x)ᶜ ∧ Neighborhood.distance (spare x) (spare x)ᶜ=2*n+2 := by
  constructor
  · apply (Balance.equilibrium_support F β _).mpr
    rw [Finset.card_compl,spare_size,site_count]; omega
  · simpa only [Neighborhood.distance,symmDiff_compl_self,Finset.top_eq_univ,Finset.card_univ] using site_count n

theorem complement_spare (x : Fin n→Bool) :
    (spare (fun i=> !x i))ᶜ=layout x := by
  ext s
  rcases s with ⟨i,b⟩|b
  · cases b <;> cases h : x i <;> simp [layout,spare,signal,anchor,beacon,h]
  · cases b <;> simp [layout,spare,signal,anchor,beacon]

/-- For every actual satisfying assignment, one member of the initial
ensemble has a positive one-step transition to its maximally distant ground
layout. -/
theorem opposite_ground (F : CNF (Fin n)) (β : ℝ) (x : Fin n→Bool) (model : F.eval x=true) :
    layout x ∈ Cooling.ground F ∧
    0<(refresh F β).prob (spare (fun i=> !x i)) (layout x) ∧
    Neighborhood.distance (spare (fun i=> !x i)) (layout x)=2*n+2 := by
  have both:=opposite F β (fun i=> !x i)
  rw [complement_spare] at both
  refine ⟨Finset.mem_filter.mpr ⟨by simp [Cooling.allowed,layout_size],?_⟩,both⟩
  exact (DetectorPlacementMeasurement.missed_zero_iff ..).mpr ((hit_padded ..).mpr ((layout_iff ..).mpr model))

/-- The least possible update-radius bound is the full number of sites,
even when the starting layouts are taken from the feasible spare ensemble. -/
theorem bounded_iff (F : CNF (Fin n)) (β : ℝ) (r : ℕ) :
    Locality.bounded (refresh F β) r ↔ 2*n+2≤r := by
  constructor
  · intro bound
    obtain ⟨pos,far⟩:=opposite F β (fun _=>false)
    exact far ▸ bound _ _ pos
  · intro cap S T _
    exact (Finset.card_le_univ (S ∆ T)).trans ((site_count n).le.trans cap)

end Refresh
end
end PhysicalPnp.DetectorPlacement
