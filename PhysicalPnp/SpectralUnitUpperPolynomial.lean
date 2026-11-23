import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! An explicit monic filter for a block of independent positive units.
The roots are the odd defect counts from three through twice the degree plus
one. Comparing the top coefficients with a consecutive-root polynomial
reduces the trace computation to a finite difference. -/

namespace PhysicalPnp.SpectralUnitUpper
open Polynomial

def oddRoots (n : ℕ) : List ℕ := (List.range (n/2)).map (fun j=>2*j+3)

noncomputable def factors (r : ℕ→ℕ) (d : ℕ) : ℚ[X] :=
  ∏ j∈Finset.range d, (X-C (r j : ℚ))

noncomputable def oddFilter (d : ℕ) : ℚ[X] := factors (fun j=>2*j+3) d
noncomputable def witness (n : ℕ) := oddFilter (n/2)
noncomputable def consecutive (n : ℕ) : ℚ[X] := factors (·+1) n
noncomputable def scoreForm (d : ℕ) : ℚ[X] := (X-C 1)*oddFilter d^2
noncomputable def evenReference (d : ℕ) : ℚ[X] := (X-C (1+3*(d:ℚ)))*consecutive (2*d)

theorem factors_monic (r : ℕ→ℕ) (d : ℕ) : (factors r d).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

@[simp] theorem factors_degree (r : ℕ→ℕ) (d : ℕ) : (factors r d).natDegree=d := by
  rw [factors,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

theorem witness_degree (n : ℕ) : (witness n).natDegree=n/2 := factors_degree _ _

theorem roots_product (n : ℕ) : witness n=((oddRoots n).map (fun j : ℕ=>X-C (j:ℚ))).prod := by
  have h (d : ℕ) : factors (fun j=>2*j+3) d =
      ((List.range d).map (fun j => X-C ((2*j+3:ℕ):ℚ))).prod := by
    induction d with
    | zero => simp [factors]
    | succ d ih =>
      rw [factors,Finset.prod_range_succ,←factors,List.range_succ,List.map_append,List.prod_append,ih]
      simp
  simpa only [oddRoots,List.map_map,Function.comp_def] using h (n/2)

def evaluate (n : ℕ) (u : ℚ) := ((oddRoots n).map (fun j : ℕ => u-(j:ℚ))).prod

theorem evaluate_eq (n : ℕ) (u : ℚ) : evaluate n u=(witness n).eval u := by
  rw [roots_product,evaluate]
  induction oddRoots n with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons,List.prod_cons,eval_mul,eval_sub,eval_X,eval_C,ih]

theorem roots_length (n : ℕ) : (oddRoots n).length=n/2 := by simp [oddRoots]

private theorem factors_step (r : ℕ→ℕ) (d : ℕ) :
    factors r (d+1) = factors r d*(X-C (r d:ℚ)) := Finset.prod_range_succ _ _

theorem factor_root (r : ℕ→ℕ) (d j : ℕ) (hj : j<d) : (factors r d).eval (r j:ℚ)=0 := by
  unfold factors
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)

theorem consecutive_zero (n k : ℕ) (positive : 0<k) (within : k≤n) :
    (consecutive n).eval (k:ℚ)=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  exact factor_root (·+1) n j (by omega)

theorem consecutive_at_origin (n : ℕ) :
    (consecutive n).eval 0=(-1:ℚ)^n*(n.factorial:ℚ) := by
  unfold consecutive
  induction n with
  | zero => simp [factors]
  | succ n ih =>
    rw [factors_step,Polynomial.eval_mul,ih,pow_succ,Nat.factorial_succ]
    simp only [eval_sub,eval_X,eval_C,zero_sub,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem odd_zero (n k : ℕ) (within : k≤n) (odd : k%2=1) :
    (scoreForm (n/2)).eval (k:ℚ)=0 := by
  by_cases first : k=1
  · subst k; simp [scoreForm]
  · let j := (k-3)/2
    have same : k=2*j+3 := by dsimp [j]; omega
    have h := factor_root (fun i=>2*i+3) (n/2) j (by dsimp [j]; omega)
    change (oddFilter (n/2)).eval ((2*j+3:ℕ):ℚ)=0 at h
    rw [←same] at h
    simp [scoreForm,h]

private theorem odd_sum (d : ℕ) : (∑ j∈Finset.range d, ((2*j+3:ℕ):ℚ)) = (d:ℚ)*(d+2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem consecutive_sum (n : ℕ) :
    (∑ j∈Finset.range n, ((j+1:ℕ):ℚ)) = (n:ℚ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem score_monic (d : ℕ) : (scoreForm d).Monic :=
  (monic_X_sub_C _).mul ((factors_monic _ d).pow 2)

private theorem score_degree (d : ℕ) : (scoreForm d).natDegree=2*d+1 := by
  rw [scoreForm,oddFilter,natDegree_mul (monic_X_sub_C _).ne_zero ((factors_monic _ _).pow 2).ne_zero,
    natDegree_X_sub_C,natDegree_pow]
  simp [Nat.add_comm]

private theorem score_next (d : ℕ) : (scoreForm d).nextCoeff = -1-2*(d:ℚ)*(d+2) := by
  rw [scoreForm,oddFilter,(monic_X_sub_C _).nextCoeff_mul ((factors_monic _ _).pow 2),nextCoeff_X_sub_C,
    (factors_monic _ _).nextCoeff_pow]
  change -1+2 • (factors (fun j=>2*j+3) d).nextCoeff = _
  rw [factors,prod_X_sub_C_nextCoeff,odd_sum]
  ring

private theorem compare_monic (d : ℕ) : (evenReference d).Monic :=
  (monic_X_sub_C _).mul (factors_monic _ _)

private theorem compare_degree (d : ℕ) : (evenReference d).natDegree=2*d+1 := by
  rw [evenReference,consecutive,natDegree_mul (monic_X_sub_C _).ne_zero (factors_monic _ _).ne_zero,natDegree_X_sub_C]
  simp [Nat.add_comm]

private theorem compare_next (d : ℕ) : (evenReference d).nextCoeff = -1-2*(d:ℚ)*(d+2) := by
  rw [evenReference,consecutive,(monic_X_sub_C _).nextCoeff_mul (factors_monic _ _),nextCoeff_X_sub_C]
  rw [factors,prod_X_sub_C_nextCoeff,consecutive_sum]
  push_cast
  ring

private theorem low_after_cancel (p q : ℚ[X]) (n : ℕ) (pos : 0<n)
    (pl : p.natDegree≤n+1) (ql : q.natDegree≤n+1)
    (hi : p.coeff (n+1)=q.coeff (n+1)) (lo : p.coeff n=q.coeff n) :
    (p-q).natDegree<n := by
  suffices h : (p-q).natDegree≤n-1 by omega
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  by_cases top : k=n+1
  · rw [top,hi,sub_self]
  · by_cases second : k=n
    · rw [second,lo,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<k),sub_self]

theorem odd_remainder (d : ℕ) :
    (scoreForm d-consecutive (2*d+1)).natDegree<2*d+1 := by
  have p := score_degree d
  have q : (consecutive (2*d+1)).natDegree=2*d+1 := factors_degree _ _
  apply low_after_cancel _ _ _ (by omega) (by omega) (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  · exact ((p ▸ (score_monic d).coeff_natDegree)).trans (q ▸ (factors_monic _ _).coeff_natDegree).symm

theorem even_remainder (d : ℕ) (positive : 0<d) :
    (scoreForm d-evenReference d).natDegree<2*d := by
  have p := score_degree d
  have q := compare_degree d
  apply low_after_cancel _ _ _ (by omega) p.le q.le
  · exact ((p ▸ (score_monic d).coeff_natDegree)).trans (q ▸ (compare_monic d).coeff_natDegree).symm
  · have a := nextCoeff_of_natDegree_pos (by omega : 0<(scoreForm d).natDegree)
    have t := nextCoeff_of_natDegree_pos (by omega : 0<(evenReference d).natDegree)
    rw [p] at a
    rw [q] at t
    exact a.symm.trans ((score_next d).trans ((compare_next d).symm.trans t))

end PhysicalPnp.SpectralUnitUpper
