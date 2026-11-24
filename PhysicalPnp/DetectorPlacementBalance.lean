import PhysicalPnp.DetectorPlacementTrap
import PhysicalPnp.DetectorPlacementMetropolis

/-! Reversibility of one-site Metropolis updates on sensor placements.
Invalid states carry zero equilibrium weight. The energy for the physical
board is the fraction of equally likely pulses it misses. -/
namespace PhysicalPnp.DetectorPlacement.Balance

open scoped BigOperators
open Std.Sat GibbsBarrier

noncomputable section

def weight {X : Type*} (valid : X → Prop) [DecidablePred valid] (E : X → ℝ) (β : ℝ) (x : X) : ℝ :=
  if valid x then Real.exp (-β*E x) else 0

theorem metropolis_flux (β a b : ℝ) :
    Real.exp (-β*a) * min 1 (Real.exp (-β*(b-a))) =
      Real.exp (-β*b) * min 1 (Real.exp (-β*(a-b))) := by
  simp only [mul_min_of_nonneg _ _ (Real.exp_pos _).le,mul_one,←Real.exp_add]
  rw [show -β*a + -β*(b-a) = -β*b by ring,show -β*b + -β*(a-b) = -β*a by ring,min_comm]

theorem stationary_of_balance {X : Type*} [Fintype X] (K : Kernel X) (w : X→ℝ)
    (balance : ∀ x y, w x * K.prob x y = w y * K.prob y x) (y : X) :
    (∑ x, w x * K.prob x y) = w y := by
  simp only [balance (y:=y),←Finset.mul_sum,K.total,mul_one]

def probability {X : Type*} [Fintype X] (w : X→ℝ) (x : X) := w x/(∑ y,w y)

theorem probability_total {X : Type*} [Fintype X] (w : X→ℝ) (mass : (∑ y,w y) ≠ 0) :
    (∑ x, probability w x) = 1 := by
  simp only [probability,←Finset.sum_div,div_self mass]

theorem probability_stationary {X : Type*} [Fintype X] (K : Kernel X) (w : X→ℝ)
    (balance : ∀ x y, w x * K.prob x y = w y * K.prob y x) (y : X) :
    (∑ x, probability w x * K.prob x y) = probability w y := by
  apply stationary_of_balance
  intro a b
  simp only [probability,div_mul_eq_mul_div,balance a b]

section Kernel

open DetectorPlacementMetropolis (acceptance toggle toggle_twice toggle_ne site chain)

variable {I : Type*} [DecidableEq I]

theorem toggle_balance (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ)
    (β : ℝ) (S : Finset I) (i : I) :
    weight valid E β S * acceptance valid E β S i =
      weight valid E β (toggle S i) * acceptance valid E β (toggle S i) i := by
  by_cases start : valid S <;> by_cases dest : valid (toggle S i)
  · simpa only [weight,acceptance,start,dest,toggle_twice,and_self,if_true] using
      metropolis_flux β (E S) (E (toggle S i))
  all_goals simp [weight,acceptance,start,dest]

variable [Fintype I]

theorem site_balance (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ)
    (β : ℝ) (i : I) (S T : Finset I) :
    weight valid E β S * (site valid E β i).prob S T =
      weight valid E β T * (site valid E β i).prob T S := by
  by_cases same : S=T
  · subst T; rfl
  by_cases move : T=toggle S i
  · subst T
    simpa [site,toggle_ne,Ne.symm (toggle_ne S i)] using toggle_balance valid E β S i
  · have back : S≠toggle T i := by
      intro eq
      exact move (by rw [eq,toggle_twice])
    simp [site,same,Ne.symm same,move,back]

/-- Any fixed distribution over sites preserves detailed balance. -/
theorem mixture_balance (law : GibbsSingleSpin.Law I) (valid : Finset I → Prop) [DecidablePred valid]
    (E : Finset I → ℝ) (β : ℝ) (S T : Finset I) :
    weight valid E β S * (GibbsSingleSpin.mixture law (site valid E β)).prob S T =
      weight valid E β T * (GibbsSingleSpin.mixture law (site valid E β)).prob T S := by
  simp only [GibbsSingleSpin.mixture,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (weight valid E β S),site_balance valid E β i S T,mul_left_comm]

variable [Nonempty I]

theorem detailed_balance (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ)
    (β : ℝ) (S T : Finset I) :
    weight valid E β S * (chain valid E β).prob S T =
      weight valid E β T * (chain valid E β).prob T S :=
  mixture_balance (WarmScanCoupling.uniform I) valid E β S T

theorem stationary (valid : Finset I → Prop) [DecidablePred valid] (E : Finset I → ℝ)
    (β : ℝ) (T : Finset I) :
    (∑ S, weight valid E β S * (chain valid E β).prob S T) = weight valid E β T :=
  stationary_of_balance _ _ (detailed_balance valid E β) T

end Kernel

theorem detector_weight (F : CNF (Fin n)) (β : ℝ) (S : Pattern n) :
    weight (fun T : Pattern n => T.card≤n+1) (Trap.energy F) β S =
      if S ∈ Cooling.allowed n then Cooling.factor F β ^ Cooling.loss F S else 0 := by
  simp only [weight,Cooling.allowed,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · rw [Cooling.factor,←Real.exp_nat_mul,Trap.energy]
    congr 1
    ring
  · rfl

theorem detector_partition (F : CNF (Fin n)) (β : ℝ) :
    (∑ S, weight (fun T : Pattern n => T.card≤n+1) (Trap.energy F) β S) =
      Cooling.partition F (Cooling.factor F β) := by
  simp only [detector_weight,Cooling.partition]
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem detector_partition_pos (F : CNF (Fin n)) (β : ℝ) :
    0 < Cooling.partition F (Cooling.factor F β) := by
  apply Finset.sum_pos
  · exact fun S _ => pow_pos (Real.exp_pos _) _
  · exact ⟨∅,by simp [Cooling.allowed]⟩

def equilibrium (F : CNF (Fin n)) (β : ℝ) :=
  probability (weight (fun S : Pattern n => S.card≤n+1) (Trap.energy F) β)

theorem equilibrium_nonneg (F : CNF (Fin n)) (β : ℝ) (S : Pattern n) : 0 ≤ equilibrium F β S := by
  rw [equilibrium,probability,detector_partition,detector_weight]
  apply div_nonneg _ (detector_partition_pos F β).le
  split
  · exact (pow_pos (Real.exp_pos _) _).le
  · exact le_rfl

theorem equilibrium_support (F : CNF (Fin n)) (β : ℝ) (S : Pattern n) :
    0 < equilibrium F β S ↔ S.card≤n+1 := by
  rw [equilibrium,probability,detector_partition,weight]
  by_cases good : S.card≤n+1
  · simp only [good,if_true,iff_true]
    exact div_pos (Real.exp_pos _) (detector_partition_pos F β)
  · simp [good]

theorem equilibrium_total (F : CNF (Fin n)) (β : ℝ) : ∑ S, equilibrium F β S = 1 := by
  apply probability_total
  rw [detector_partition]
  exact (detector_partition_pos F β).ne'

theorem equilibrium_stationary (F : CNF (Fin n)) (β : ℝ) (T : Pattern n) :
    (∑ S, equilibrium F β S *
      (DetectorPlacementMetropolis.chain (fun U : Pattern n => U.card≤n+1) (Trap.energy F) β).prob S T)
      = equilibrium F β T :=
  probability_stationary _ _ (detailed_balance _ _ _) T

theorem ground_probability (F : CNF (Fin n)) (β : ℝ) :
    (∑ S ∈ Cooling.ground F, equilibrium F β S) = Cooling.success F (Cooling.factor F β) := by
  simp only [equilibrium,probability,detector_partition,←Finset.sum_div,Cooling.success]
  congr 1
  have one (S : Pattern n) (mem : S ∈ Cooling.ground F) :
      weight (fun T : Pattern n => T.card≤n+1) (Trap.energy F) β S=1 := by
    obtain ⟨valid,hit⟩ := Finset.mem_filter.mp mem
    rw [detector_weight,if_pos valid,hit,pow_zero]
  simp [Finset.sum_congr rfl one]

end
end PhysicalPnp.DetectorPlacement.Balance
