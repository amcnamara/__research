import PhysicalPnp.FixedBathWire
import PhysicalPnp.ReferenceReadout

/-! Sum out independent chains attached to Boolean tests of a system state. -/

namespace PhysicalPnp.ChainDecoration

open scoped BigOperators

variable {I A B : Type*} [Fintype I]

abbrev Aux (I : Type*) (n : ℕ) := I → HotChain.Spins n

/-- Each failing Boolean test contributes one unit to the undecorated energy. -/
def baseEnergy (bad : A → I → Bool) (a : A) : ℕ := ∑ i, if bad a i then 1 else 0

/-- One chain per test, with that test at the left endpoint and false at the right endpoint. -/
def decoratedEnergy (n : ℕ) (bad : A → I → Bool) (s : A × Aux I n) : ℕ :=
  ∑ i, HotChain.energy n (bad s.1 i) false (s.2 i)

theorem base_eq_card (bad : A → I → Bool) (a : A) :
    baseEnergy bad a = (Finset.univ.filter (fun i => bad a i=true)).card := by
  simp only [baseEnergy,Finset.card_filter]

theorem aux_count [DecidableEq I] (n : ℕ) : Fintype.card (Aux I n) = 2^(n*Fintype.card I) := by
  simp [Aux,HotChain.Spins,Fintype.card_fun,pow_mul]

theorem energy_le (n : ℕ) (bad : A → I → Bool) (s : A × Aux I n) :
    decoratedEnergy n bad s ≤ (n+1)*Fintype.card I := by
  calc
    _ ≤ ∑ _ : I, (n+1) := Finset.sum_le_sum (fun i _ => HotChain.energy_le n (bad s.1 i) false (s.2 i))
    _ = _ := by simp [Nat.mul_comm]

theorem zero_iff (n : ℕ) (bad : A → I → Bool) (a : A) (x : Aux I n) :
    decoratedEnergy n bad (a,x)=0 ↔ baseEnergy bad a=0 ∧ x=(fun _ _ => false) := by
  have source : baseEnergy bad a=0 ↔ ∀ i, bad a i=false := by
    simp [base_eq_card,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]
  rw [source]
  simp only [decoratedEnergy,Finset.sum_eq_zero_iff_of_nonneg (f := fun i => HotChain.energy n (bad a i) false (x i))
    (fun i _ => Nat.zero_le _),Finset.mem_univ,true_implies,HotChain.energy_zero]
  constructor
  · intro h
    exact ⟨fun i => (h i).1,funext fun i => funext (h i).2⟩
  · rintro ⟨h,rfl⟩ i
    exact ⟨h i,fun _ => rfl⟩

def groundEquiv (n : ℕ) (bad : A → I → Bool) :
    {s : A × Aux I n // decoratedEnergy n bad s=0} ≃ {a : A // baseEnergy bad a=0} where
  toFun s := ⟨s.val.1,((zero_iff n bad s.val.1 s.val.2).mp s.property).1⟩
  invFun a := ⟨(a.val,fun _ _ => false),(zero_iff ..).mpr ⟨a.property,rfl⟩⟩
  left_inv s := Subtype.ext (Prod.ext rfl ((zero_iff ..).mp s.property).2.symm)
  right_inv _ := rfl

variable [DecidableEq I]

/-- Independence at fixed outer state exchanges the sum over all auxiliary
assignments with the product of the individually summed two-terminal weights. -/
theorem hidden_product (n : ℕ) (bad : A → I → Bool) (a : A) (z : ℚ) :
    (∑ x : Aux I n, z^decoratedEnergy n bad (a,x)) =
      ∏ i, Gibbs.partition (HotChain.energy n (bad a i) false) z := by
  simp only [decoratedEnergy,← Finset.prod_pow_eq_pow_sum,Gibbs.partition]
  exact (Fintype.prod_sum (fun (i : I) (u : HotChain.Spins n) => z^HotChain.energy n (bad a i) false u)).symm

theorem hidden_weight_of (n : ℕ) (bad : A → I → Bool) (a : A) (z prefactor eff : ℚ)
    (wire : ∀ b : Bool, Gibbs.partition (HotChain.energy n b false) z = prefactor*eff^(if b then 1 else 0 : ℕ)) :
    (∑ x : Aux I n, z^decoratedEnergy n bad (a,x)) = prefactor^Fintype.card I * eff^baseEnergy bad a := by
  rw [hidden_product]
  simp only [wire,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,baseEnergy]

/-- The same prefactor applies to every observable of the original state,
including an event indicator, because the factor count is independent of the state. -/
theorem weighted_sum_of [Fintype A] (n : ℕ) (bad : A → I → Bool) (observable : A → ℚ) (z prefactor eff : ℚ)
    (wire : ∀ b : Bool, Gibbs.partition (HotChain.energy n b false) z = prefactor*eff^(if b then 1 else 0 : ℕ)) :
    (∑ s : A × Aux I n, observable s.1 * z^decoratedEnergy n bad s) =
      prefactor^Fintype.card I * ∑ a, observable a * eff^baseEnergy bad a := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ x : Aux I n, observable a * z^decoratedEnergy n bad (a,x)) = _
  rw [← Finset.mul_sum,hidden_weight_of n bad a z prefactor eff wire]
  ring

theorem partition_of [Fintype A] (n : ℕ) (bad : A → I → Bool) (z prefactor eff : ℚ)
    (wire : ∀ b : Bool, Gibbs.partition (HotChain.energy n b false) z = prefactor*eff^(if b then 1 else 0 : ℕ)) :
    Gibbs.partition (decoratedEnergy n bad) z = prefactor^Fintype.card I * Gibbs.partition (baseEnergy bad) eff := by
  simpa only [one_mul,Gibbs.partition] using weighted_sum_of n bad (fun _ => 1) z prefactor eff wire

theorem occupancy_of [Fintype A] [Fintype B] (n : ℕ) (off : A → I → Bool) (on : B → I → Bool)
    (z prefactor eff : ℚ) (nonzero : prefactor ≠ 0)
    (wire : ∀ b : Bool, Gibbs.partition (HotChain.energy n b false) z = prefactor*eff^(if b then 1 else 0 : ℕ)) :
    ReferenceReadout.occupancy (decoratedEnergy n off) (decoratedEnergy n on) z =
      ReferenceReadout.occupancy (baseEnergy off) (baseEnergy on) eff := by
  rw [ReferenceReadout.occupancy,partition_of n off z prefactor eff wire,partition_of n on z prefactor eff wire,← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero _ nonzero)

/-- At bath fugacity one half, summing the n hidden spins on every chain
implements the same effective fugacity for every test of the original state. -/
theorem hidden_weight (n : ℕ) (bad : A → I → Bool) (a : A) :
    (∑ x : Aux I n, (1/2:ℚ)^decoratedEnergy n bad (a,x)) =
      FixedBathWire.scale n ^ Fintype.card I *
      HotReadout.fugacity (FixedBathWire.radix n) ^ baseEnergy bad a :=
  hidden_weight_of n bad a _ _ _ (FixedBathWire.weight_eq n)

theorem partition_eq [Fintype A] (n : ℕ) (bad : A → I → Bool) :
    Gibbs.partition (decoratedEnergy n bad) (1/2) =
      FixedBathWire.scale n ^ Fintype.card I *
      Gibbs.partition (baseEnergy bad) (HotReadout.fugacity (FixedBathWire.radix n)) :=
  partition_of n bad _ _ _ (FixedBathWire.weight_eq n)

/-- The common factor cancels between sectors with the same term set and chain length. -/
theorem occupancy_eq [Fintype A] [Fintype B] (n : ℕ) (off : A → I → Bool) (on : B → I → Bool) :
    ReferenceReadout.occupancy (decoratedEnergy n off) (decoratedEnergy n on) (1/2) =
      ReferenceReadout.occupancy (baseEnergy off) (baseEnergy on)
        (HotReadout.fugacity (FixedBathWire.radix n)) :=
  occupancy_of n off on _ _ _ (FixedBathWire.scale_pos n).ne' (FixedBathWire.weight_eq n)

/-- Direct enumeration for one always-satisfied off test and one always-violated on test.
Two internal spins replace the effective logical fugacity 13/14. -/
theorem two_spin_control :
    ReferenceReadout.occupancy (decoratedEnergy 2 (fun (_ : Unit) (_ : Unit) => false))
      (decoratedEnergy 2 (fun (_ : Unit) (_ : Unit) => true)) (1/2) = 13/27 := by
  have one (b : Bool) : Gibbs.partition (decoratedEnergy 2 (fun (_ : Unit) (_ : Unit) => b)) (1/2) =
      HotChain.partition 2 b false (1/2:ℚ) := by
    rw [Gibbs.partition,Fintype.sum_prod_type,Fintype.sum_unique,hidden_product,Fintype.prod_unique]
    rfl
  have z (b : Bool) : HotChain.partition 0 b false (1/2:ℚ) = (1/2:ℚ)^HotChain.mismatch b false := by
    simp [HotChain.partition,HotChain.energy]
  rw [ReferenceReadout.occupancy,one,one]
  simp only [HotChain.step 1,HotChain.step 0,z]
  norm_num [HotChain.mismatch]

end PhysicalPnp.ChainDecoration
