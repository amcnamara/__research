import PhysicalPnp.DetectorPlacementLocality

/-! Two-state thermal updates on a finite space. Each proposal pairs states by an
involution. Metropolis acceptance and a conditional Gibbs draw both satisfy
detailed balance, including at zero-weight states outside the sensor budget. -/
namespace PhysicalPnp.DetectorPlacement.Quench

open GibbsBarrier (Kernel average Subinvariant)
open scoped BigOperators

noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def exchange (f : X → X) (a : X → ℝ) (lo : ∀ x, 0 ≤ a x) (hi : ∀ x, a x ≤ 1) :
    Kernel X where
  prob x y := (if y=x then 1-a x else 0) + (if y=f x then a x else 0)
  nonneg x y := add_nonneg (ite_nonneg (sub_nonneg.mpr (hi x)) le_rfl) (ite_nonneg (lo x) le_rfl)
  total x := by simp [Finset.sum_add_distrib]

theorem exchange_average (f : X → X) (a : X → ℝ) (lo hi) (g : X → ℝ) (x : X) :
    average (exchange f a lo hi) g x = (1-a x)*g x + a x*g (f x) := by
  simp [average,exchange,add_mul,ite_mul,Finset.sum_add_distrib]

theorem exchange_support (f : X → X) (a : X → ℝ) (lo hi) (x y : X)
    (positive : 0 < (exchange f a lo hi).prob x y) : y=x ∨ y=f x := by
  by_contra! neither
  simp [exchange,neither.1,neither.2] at positive

theorem exchange_balance (w : X → ℝ) (f : X → X) (inv : Function.Involutive f)
    (a : X → ℝ) (lo hi) (flux : ∀ x,w x*a x=w (f x)*a (f x)) (x y : X) :
    w x*(exchange f a lo hi).prob x y = w y*(exchange f a lo hi).prob y x := by
  by_cases same : x=y
  · subst y; rfl
  by_cases dest : y=f x
  · subst y
    simpa [exchange,same,Ne.symm same,inv x] using flux x
  · have back : x≠f y := fun h => dest (by rw [h,inv y])
    simp [exchange,same,Ne.symm same,dest,back]

/-- Metropolis acceptance in weight coordinates, freezing a zero-weight start. -/
def acceptance (w : X → ℝ) (f : X → X) (x : X) : ℝ :=
  if w x=0 then 0 else min 1 (w (f x)/w x)

omit [Fintype X] [DecidableEq X] in
theorem acceptance_mem (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X) (x : X) :
    0≤acceptance w f x ∧ acceptance w f x≤1 := by
  unfold acceptance
  split
  · norm_num
  · exact ⟨le_min zero_le_one (div_nonneg (hw _) (hw _)),min_le_left ..⟩

omit [Fintype X] [DecidableEq X] in
theorem accepted_weight (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X) (x : X) :
    w x*acceptance w f x=min (w x) (w (f x)) := by
  by_cases zero : w x=0
  · simp [zero, min_eq_left (hw _)]
  · have cancel : w x*(w (f x)/w x)=w (f x) := by field_simp
    simp [acceptance,zero,mul_min_of_nonneg _ _ (hw x),cancel]

def metropolis (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X) : Kernel X :=
  exchange f (acceptance w f) (fun x=>(acceptance_mem w hw f x).1)
    (fun x=>(acceptance_mem w hw f x).2)

theorem metropolis_stable (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X)
    (inv : Function.Involutive f) : Subinvariant (metropolis w hw f) w := by
  intro x
  apply (Balance.stationary_of_balance _ _ _ x).le
  apply exchange_balance w f inv
  intro y
  rw [accepted_weight w hw,accepted_weight w hw,inv y,min_comm]

/-- The other member of the pair is selected in proportion to its weight. -/
def bathChance (w : X → ℝ) (f : X → X) (x : X) := w (f x)/(w x + w (f x))

omit [Fintype X] [DecidableEq X] in
theorem bath_mem (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X) (x : X) :
    0≤bathChance w f x ∧ bathChance w f x≤1 :=
  ⟨div_nonneg (hw _) (add_nonneg (hw _) (hw _)),
   div_le_one_of_le₀ (by linarith only [hw x]) (add_nonneg (hw _) (hw _))⟩

def bath (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X) : Kernel X :=
  exchange f (bathChance w f) (fun x=>(bath_mem w hw f x).1) (fun x=>(bath_mem w hw f x).2)

theorem bath_stable (w : X → ℝ) (hw : ∀ x,0≤w x) (f : X → X)
    (inv : Function.Involutive f) : Subinvariant (bath w hw f) w := by
  intro x
  apply (Balance.stationary_of_balance _ _ _ x).le
  apply exchange_balance w f inv
  intro y
  simp only [bathChance,inv y,mul_div_assoc']
  rw [add_comm (w y),mul_comm (w y)]

end
end PhysicalPnp.DetectorPlacement.Quench
