import PhysicalPnp.DetectorPlacementKinetics

/-! A uniformly chosen beacon layout has the same Gibbs weight for each of
its 2^n sign choices. Domination by that measure controls the probability
of entering a small set of neighbors of a rare perfect design. -/
namespace PhysicalPnp.DetectorPlacement.Locality

open Std.Sat Cooling GibbsBarrier
open scoped BigOperators

noncomputable def weight (F : CNF (Fin n)) (beta : ℝ) :=
  Balance.weight (fun S : Pattern n=>S.card≤n+1) (Trap.energy F) beta

def stable (F : CNF (Fin n)) (beta : ℝ) (K : Kernel (Pattern n)) := Subinvariant K (weight F beta)

noncomputable def start (n : ℕ) (S : Pattern n) : ℝ := if S∈shelf n then 1/(2:ℝ)^n else 0

noncomputable def uniformHit (F : CNF (Fin n)) (K : Kernel (Pattern n)) (t : ℕ) :=
  (∑ x : Fin n→Bool,hit K (fun S=>S∈ground F) t (spare x))/(2:ℝ)^n

theorem start_mass (n : ℕ) (f : Pattern n→ℝ) :
    mass (start n) f = (∑ x : Fin n→Bool,f (spare x))/(2:ℝ)^n := by
  have inj : Set.InjOn (spare (n:=n)) (Finset.univ : Finset (Fin n→Bool)) := by
    apply Finset.card_image_iff.mp
    simpa [shelf] using shelf_size n
  calc
    mass (start n) f = ∑ S ∈ shelf n, (1/(2:ℝ)^n)*f S := by
      simp only [mass,start,ite_mul,zero_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ = (1/(2:ℝ)^n)*∑ S ∈ shelf n,f S := by rw [Finset.mul_sum]
    _ = _ := by rw [shelf,Finset.sum_image inj]; ring

theorem distribution (n : ℕ) : (∀ S,0≤start n S) ∧ (∑ S,start n S)=1 := by
  refine ⟨fun S=>by unfold start; split <;> positivity,?_⟩
  have same := start_mass n (fun _=>1)
  simpa [mass] using same

theorem warm (F : CNF (Fin n)) (beta : ℝ) (S : Pattern n) :
    start n S ≤ (1/((2:ℝ)^n*factor F beta))*weight F beta S := by
  have pos : 0<factor F beta := Real.exp_pos _
  rw [weight,Balance.detector_weight,start]
  by_cases mem : S∈shelf n
  · obtain ⟨cap,one⟩ := shelf_loss F S mem
    rw [if_pos mem,if_pos cap,one,pow_one]
    exact le_of_eq (by field_simp)
  · rw [if_neg mem]
    split <;> positivity

theorem zero_start (F : CNF (Fin n)) (S : Pattern n) (g : S∈ground F) : start n S=0 := by
  have zero := (Finset.mem_filter.mp g).2
  have outside : S∉shelf n := fun h=>by have one := (shelf_loss F S h).2; omega
  simp [start,outside]

theorem weight_bound (F : CNF (Fin n)) (beta : ℝ) (nonneg : 0≤beta) (S : Pattern n) (out : S∉ground F) :
    weight F beta S ≤ factor F beta := by
  have pos : 0≤factor F beta := (Real.exp_pos _).le
  have small : factor F beta≤1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [weight,Balance.detector_weight]
  split
  next cap =>
    have lossPos : loss F S≠0 := fun zero=>out (Finset.mem_filter.mpr ⟨cap,zero⟩)
    simpa only [pow_one] using pow_le_pow_of_le_one pos small (Nat.one_le_iff_ne_zero.mpr lossPos)
  next => exact pos

theorem actual_stable (F : CNF (Fin n)) (beta : ℝ) : stable F beta (Kinetics.chain F beta) :=
  fun S=>(Balance.stationary (fun U : Pattern n=>U.card≤n+1) (Trap.energy F) beta S).le

theorem nonnegative_weight (F : CNF (Fin n)) (beta : ℝ) (S : Pattern n) : 0≤weight F beta S := by
  rw [weight,Balance.weight]
  split <;> positivity

end PhysicalPnp.DetectorPlacement.Locality
