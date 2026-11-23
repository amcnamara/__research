import PhysicalPnp.EqualityChainCutEnergy
import PhysicalPnp.HotChain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The n positive unit clauses have exactly one model. Signed summation over
their Boolean cube annihilates every rational polynomial in the violation
count of degree less than n. -/

namespace PhysicalPnp.SpectralUnitLower

open Polynomial

def units (n : ℕ) : Std.Sat.CNF (Fin n) := List.ofFn fun i => [(i,true)]

def badCount (n : ℕ) (a : Fin n → Bool) := (List.ofFn a).count false

theorem violations_units (n : ℕ) (a : Fin n → Bool) : EqualityChainCut.violations (units n) a=badCount n a := by
  have tally (xs : List (Fin n)) :
      EqualityChainCut.violations (xs.map (fun i => [(i,true)])) a = (xs.map a).count false := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      cases h : a i <;> simp [EqualityChainCut.violations,Std.Sat.CNF.Clause.eval,List.count_cons,h] at ih ⊢ <;> omega
  simpa [units,badCount,List.ofFn_eq_map] using tally (List.finRange n)

theorem count_cons (n : ℕ) (bit : Bool) (a : Fin n → Bool) :
    badCount (n+1) (Fin.cons bit a)=badCount n a+(if bit then 0 else 1) := by
  cases bit <;> simp [badCount,List.ofFn_succ,Function.comp_def,List.count_cons]

theorem all_true (n : ℕ) : (units n).eval (fun _ => true)=true := by
  apply (HotReadout.violations_zero ..).mp
  change EqualityChainCut.violations (units n) _=0
  simp [violations_units,badCount,List.ofFn_const,List.count_replicate]

def model (n : ℕ) : ParsimoniousCNF.Models (units n) := ⟨fun _=>true,all_true n⟩

theorem exact_cut (n : ℕ) :
    IsingImprovement.weight (units n) (IsingImprovement.cutOfModel (units n) (model n)) = -2 :=
  IsingImprovement.cutOfModel_weight ..

/-- Signed even-minus-odd sum, without dividing by the number of assignments. -/
noncomputable def alternating (n : ℕ) (p : Polynomial ℚ) : ℚ :=
  ∑ a : Fin n → Bool,(-1:ℚ)^(badCount n a)*p.eval (badCount n a:ℚ)

noncomputable def difference (p : Polynomial ℚ) := p-p.comp (X+1)

theorem alternating_step (n : ℕ) (p : Polynomial ℚ) :
    alternating (n+1) p=alternating n (difference p) := by
  unfold alternating
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
    (fun a => (-1:ℚ)^(badCount (n+1) a)*p.eval (badCount (n+1) a:ℚ)),Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ a : Fin n → Bool,(-1:ℚ)^(badCount (n+1) (Fin.cons true a))*
    p.eval (badCount (n+1) (Fin.cons true a):ℚ))+
    (∑ a : Fin n → Bool,(-1:ℚ)^(badCount (n+1) (Fin.cons false a))*
    p.eval (badCount (n+1) (Fin.cons false a):ℚ))=_
  simp only [count_cons,if_true,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_succ,pow_succ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [difference,eval_comp]
  ring

theorem difference_degree (p : Polynomial ℚ) (hp : p≠0) : (difference p).degree<p.degree := by
  let q : Polynomial ℚ := X+1
  have dq : q.natDegree=1 := by simpa [q] using natDegree_X_add_C (1:ℚ)
  have monic : q.Monic := by simpa [q] using monic_X_add_C (1:ℚ)
  have lead : (p.comp q).leadingCoeff=p.leadingCoeff := by
    rw [leadingCoeff_comp (by omega : q.natDegree≠0),monic.leadingCoeff,one_pow,mul_one]
  have nz : p.comp q≠0 := by
    intro z
    rw [z,leadingCoeff_zero] at lead
    exact (leadingCoeff_ne_zero.mpr hp) lead.symm
  apply degree_sub_lt (q:=p.comp q) _ hp lead.symm
  rw [degree_eq_natDegree hp,degree_eq_natDegree nz,natDegree_comp,dq,Nat.mul_one]

private theorem cancel_degree (n : ℕ) (p : Polynomial ℚ) (small : p.degree<(n:WithBot ℕ)) : alternating n p=0 := by
  induction n generalizing p with
  | zero =>
    by_cases z : p=0
    · simp [z,alternating]
    · rw [degree_eq_natDegree z] at small
      exact (Nat.not_lt_zero _ (by exact_mod_cast small)).elim
  | succ n ih =>
    by_cases z : p=0
    · simp [z,alternating]
    · rw [alternating_step]
      apply ih
      apply lt_of_lt_of_le (difference_degree p z)
      rw [degree_eq_natDegree z] at small ⊢
      exact_mod_cast Nat.le_of_lt_succ (show p.natDegree<n+1 by exact_mod_cast small)

theorem cancel (n : ℕ) (p : Polynomial ℚ) (small : p.natDegree<n) : alternating n p=0 := by
  by_cases z : p=0
  · simp [z,alternating]
  · apply cancel_degree
    rw [degree_eq_natDegree z]
    exact_mod_cast small

/-- The score of a squared rational polynomial at the original CNF records. -/
noncomputable def trace (n : ℕ) (p : Polynomial ℚ) : ℚ :=
  ∑ a : Fin n → Bool, (1-(EqualityChainCut.violations (units n) a:ℚ))*
    (p.eval (EqualityChainCut.violations (units n) a:ℚ))^2

end PhysicalPnp.SpectralUnitLower
