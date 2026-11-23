import PhysicalPnp.WarmGaugeCyclesPositive

/-! The all-ferromagnetic warm partition strictly exceeds the partition of any
signing with negative sign product on an even cable set, including a pair of
oppositely signed parallel cables. -/
namespace PhysicalPnp.WarmGaugeCycles

open IsingPatchNetwork (Cable Increasing)
open WarmPatchElimination (z)
set_option synthInstance.maxSize 2048

def flux (neg : Cable N→Bool) (S : Finset (Cable N)) := ∏e∈S,spinSign (neg e)

theorem flux_cases (neg : Cable N→Bool) (S : Finset (Cable N)) : flux neg S=1 ∨ flux neg S= -1 := by
  have sign (b : Bool) : |spinSign b|=1 := by cases b <;> norm_num [spinSign]
  apply (abs_eq (by norm_num : (0:ℚ)≤1)).mp
  simp [flux,Finset.abs_prod,sign]

theorem signed_coefficient (neg : Cable N→Bool) (S : Finset (Cable N)) :
    coefficient neg S=flux neg S * coefficient (fun _=>false) S := by
  have pull (a : IsingPatchNetwork.Patches N) (e : Cable N) :
      edgeSign neg a e=spinSign (neg e)*edgeSign (fun _=>false) a e := by
    simp [edgeSign,show spinSign false=1 by rfl,mul_assoc]
  simp only [coefficient,pull,Finset.prod_mul_distrib,flux,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

abbrev partition (neg : Cable N→Bool) := Gibbs.partition (IsingSignedPatch.physicalEnergy neg) z
abbrev ferromagnetic (N : ℕ) : Cable N→Bool := fun _=>false

theorem nonzero_iff (neg : Cable N→Bool) (S : Finset (Cable N)) :
    coefficient neg S≠0 ↔ ∀i,Even (incidence i S) := by
  constructor
  · intro nonzero i
    by_contra odd
    exact nonzero (odd_zero neg S i (Nat.not_even_iff_odd.mp odd))
  · intro even
    rw [signed_coefficient neg]
    exact mul_ne_zero (by rcases flux_cases neg S with eq|eq <;> norm_num [eq])
      (positive_even S even).ne'

theorem ferro_difference (neg : Cable N→Bool) :
    partition (ferromagnetic N)-partition neg =
      ∑S : Finset (Cable N),(1-flux neg S)*(coefficient (ferromagnetic N) S*monomial S) := by
  simp only [partition,expansion]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [signed_coefficient neg]
  ring

theorem monomial_pos (S : Finset (Cable N)) : 0<monomial S :=
  Finset.prod_pos (fun e _=>WarmPatchElimination.attenuation_pos e)

private theorem term_nonneg (neg : Cable N→Bool) (S : Finset (Cable N)) :
    0≤(1-flux neg S)*(coefficient (ferromagnetic N) S*monomial S) := by
  by_cases h : ∀i,Even (incidence i S)
  · have f : flux neg S≤1 := by rcases flux_cases neg S with eq|eq <;> norm_num [eq]
    exact mul_nonneg (sub_nonneg.mpr f) (mul_pos (positive_even S h) (monomial_pos S)).le
  · obtain ⟨i,h⟩ := not_forall.mp h
    rw [odd_zero _ S i (Nat.not_even_iff_odd.mp h)]
    simp

/-- An explicit contribution to the warm partition loss from a frustrated even cable set. -/
theorem defect_lower (neg : Cable N→Bool) (S : Finset (Cable N)) (bad : flux neg S= -1) :
    2*(coefficient (ferromagnetic N) S*monomial S) ≤ partition (ferromagnetic N)-partition neg := by
  rw [ferro_difference]
  simpa only [bad,sub_neg_eq_add,one_add_one_eq_two] using
    Finset.single_le_sum (s:=Finset.univ) (fun T _=>term_nonneg neg T) (Finset.mem_univ S)

theorem frustrated (neg : Cable N→Bool) (S : Finset (Cable N)) (even : ∀i,Even (incidence i S))
    (bad : flux neg S= -1) : partition neg < partition (ferromagnetic N) := by
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (positive_even S even) (monomial_pos S)))
    (defect_lower neg S bad))

/-- Exact equality criterion, including disconnected or empty cable sets. -/
theorem ferro_eq_iff (neg : Cable N→Bool) : partition neg=partition (ferromagnetic N) ↔
    ∀S, (∀i,Even (incidence i S)) → flux neg S=1 := by
  constructor
  · intro eq S even
    exact (flux_cases neg S).resolve_right (fun bad=>(frustrated neg S even bad).ne eq)
  · intro balanced
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [ferro_difference]
    apply Finset.sum_eq_zero
    intro S _
    by_cases h : ∀i,Even (incidence i S)
    · simp [balanced S h]
    · obtain ⟨i,h⟩:=not_forall.mp h
      simp [odd_zero _ S i (Nat.not_even_iff_odd.mp h)]

theorem parallel_even (p : Increasing N) (a b : Fin 4) (different : a≠b) (i : Fin N) :
    Even (incidence i ({(p,a),(p,b)} : Finset (Cable N))) := by
  have distinct : (p,a)≠(p,b) := fun h=>different (congrArg Prod.snd h)
  by_cases hit : touches i (p,a)
  · have hit' : touches i (p,b) := hit
    simp [incidence,Finset.filter_insert,Finset.filter_singleton,hit,hit',distinct,even_two]
  · have hit' : ¬touches i (p,b) := hit
    simp [incidence,Finset.filter_insert,Finset.filter_singleton,hit,hit']

/-- Two distinct physical cables joining the same patches give a genuine quadratic term. -/
theorem parallel_positive (p : Increasing N) (a b : Fin 4) (different : a≠b) :
    0<coefficient (ferromagnetic N) {(p,a),(p,b)}*monomial {(p,a),(p,b)} :=
  mul_pos (positive_even _ (parallel_even p a b different)) (monomial_pos _)

theorem parallel_strict (neg : Cable N→Bool) (p : Increasing N) (a b : Fin 4)
    (opposite : neg (p,a)≠neg (p,b)) : partition neg<partition (ferromagnetic N) := by
  have different : a≠b := fun h=>opposite (congrArg (fun k=>neg (p,k)) h)
  have distinct : (p,a)≠(p,b) := fun h=>different (congrArg Prod.snd h)
  apply frustrated neg {(p,a),(p,b)} (parallel_even p a b different)
  cases x : neg (p,a) <;> cases y : neg (p,b) <;> simp_all [flux,spinSign,distinct]

end PhysicalPnp.WarmGaugeCycles
