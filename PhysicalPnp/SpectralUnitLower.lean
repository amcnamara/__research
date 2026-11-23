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

/-- The odd-only comparison has twice the mass at each odd assignment and
zero at each even one. All polynomial observations below order n agree. -/
theorem odd_moments (n : ℕ) (q : Polynomial ℚ) (small : q.natDegree<n) :
    (∑ a : Fin n → Bool,q.eval (badCount n a:ℚ)) =
      2*∑ a : Fin n → Bool,if Odd (badCount n a) then q.eval (badCount n a:ℚ) else 0 := by
  classical
  have term (a : Fin n → Bool) : (-1:ℚ)^(badCount n a)*q.eval (badCount n a:ℚ) =
      q.eval (badCount n a:ℚ)-2*(if Odd (badCount n a) then q.eval (badCount n a:ℚ) else 0) := by
    by_cases h : Odd (badCount n a)
    · rw [h.neg_one_pow,if_pos h]
      ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow,if_neg h]
      ring
  have zero := cancel n q small
  simp_rw [alternating,term,Finset.sum_sub_distrib,←Finset.mul_sum] at zero
  exact sub_eq_zero.mp zero

noncomputable def score (p : Polynomial ℚ) : Polynomial ℚ := (1-X)*p^2

theorem score_degree (p : Polynomial ℚ) : (score p).natDegree≤2*p.natDegree+1 := by
  have one : (1-(X:Polynomial ℚ)).natDegree≤1 := by
    simpa using natDegree_sub_le (1:Polynomial ℚ) X
  have mul : ((1-X)*p^2).natDegree≤(1-(X:Polynomial ℚ)).natDegree+(p^2).natDegree := natDegree_mul_le
  rw [natDegree_pow] at mul
  unfold score
  omega

theorem score_trace (n : ℕ) (p : Polynomial ℚ) :
    trace n p=∑ a : Fin n → Bool,(score p).eval (badCount n a:ℚ) := by
  simp [trace,score,violations_units]

theorem nonpositive (n : ℕ) (p : Polynomial ℚ) (small : 2*p.natDegree+1<n) : trace n p≤0 := by
  rw [score_trace,odd_moments n _ (lt_of_le_of_lt (score_degree p) small)]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply Finset.sum_nonpos
  intro a _
  split
  next odd =>
    have one : (1:ℚ)≤badCount n a := by
      obtain ⟨j,hj⟩ := odd
      exact_mod_cast (show 1≤badCount n a by omega)
    simpa [score] using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr one) (sq_nonneg (p.eval (badCount n a:ℚ)))
  next => exact le_rfl

theorem necessary_degree (n : ℕ) (p : Polynomial ℚ) (positive : 0<trace n p) : n/2≤p.natDegree := by
  by_contra! small
  exact (not_lt_of_ge (nonpositive n p (by omega))) positive

/-- The violation-count generating function. The all-true bits contribute
the constant factor 1, and each false bit independently contributes z. -/
theorem generating {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (∑ a : Fin n → Bool,z^(badCount n a)) = (1+z)^n := by
  induction n with
  | zero => simp [badCount]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun a => z^(badCount (n+1) a)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ a : Fin n → Bool,z^(badCount (n+1) (Fin.cons true a)))+
      (∑ a : Fin n → Bool,z^(badCount (n+1) (Fin.cons false a)))=_
    simp only [count_cons,if_true,Bool.false_eq_true,ite_false,Nat.add_zero,pow_succ,←Finset.sum_mul,ih]
    ring

/-- The same signed generating polynomial is the difference between the
equal- and opposite-endpoint open Ising chains. -/
theorem chain_gap {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (∑ a : Fin (n+1) → Bool,(-z)^(badCount (n+1) a)) =
      HotChain.partition n false false z-HotChain.partition n true false z := by
  rw [generating,HotChain.gap,sub_eq_add_neg]

theorem unit_derivatives_at_one (n j : ℕ) (small : j≤n) :
    ((derivative^[j]) (∑ a : Fin (n+1) → Bool,(-(X:Polynomial ℚ))^(badCount (n+1) a))).eval 1=0 := by
  rw [chain_gap,iterate_derivative_sub,eval_sub,HotChain.derivatives_at_one n j small,sub_self]

end PhysicalPnp.SpectralUnitLower
