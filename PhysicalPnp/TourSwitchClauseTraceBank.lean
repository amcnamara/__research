import PhysicalPnp.TourSwitchClauseEarlyTrace

/-! The complex power trace counts returns in the actual joint register.
Before any setting's main orbit returns, the trace depends only on the
unconditioned mean number of violated clauses. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat PermutationPrimitiveWave

theorem perm_matrix_pow [Fintype V] [DecidableEq V] (p : Perm V) (k : ℕ) :
    (p.permMatrix ℂ)^k=(p^k).permMatrix ℂ := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact PEquiv.toMatrix_refl.symm
  | succ k ih =>
    rw [pow_succ,pow_succ' p k,ih]
    exact (PEquiv.toMatrix_trans _ _).symm

theorem matrix_trace_returns [Fintype V] [DecidableEq V] (p : Perm V) (k : ℕ) :
    Matrix.trace ((p.permMatrix ℂ)^k)=((returnSites p k).card:ℂ) := by
  rw [perm_matrix_pow,Matrix.trace_permutation]
  have hs : Function.fixedPoints (p^k)=(returnSites p k : Set V) := by
    ext i
    simp [Function.fixedPoints,Function.IsFixedPt,returnSites]
  rw [hs,Set.ncard_coe_Finset]

theorem controlled_power (q : A→Perm V) (a : A) (x : V) (k : ℕ) :
    ((controlled q)^k) (a,x)=(a,((q a)^k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' (q a),mul_apply,mul_apply,ih]
    rfl

theorem controlled_returns [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]
    (q : A→Perm V) (k : ℕ) :
    (returnSites (controlled q) k).card=∑a,(returnSites (q a) k).card := by
  simp only [returnSites,Finset.card_filter,Fintype.sum_prod_type,controlled_power,Prod.mk.injEq,true_and]

noncomputable def powerTrace (F : CNF (Fin n)) (k : ℕ) := Matrix.trace (((device F).permMatrix ℂ)^k)

theorem uniform_violations (F : CNF (Fin n)) :
    (∑a,(EqualityChainCut.violations F a:ℚ))=(2:ℚ)^n*ClauseProductMean.mean F (fun _=>1/2) := by
  have mass (a : Fin n→Bool) : ClauseProductMean.mass (fun _=>1/2) a=1/(2:ℚ)^n := by
    have one (i : Fin n) : ClauseProductMean.bitMass (1/2) (a i)=1/2 := by
      cases a i <;> norm_num [ClauseProductMean.bitMass]
    unfold ClauseProductMean.mass
    simp_rw [one]
    simp
  rw [ClauseProductMean.mean_eq]
  simp_rw [mass]
  rw [←Finset.mul_sum]
  field_simp

theorem short_count (F : CNF (Fin n)) (k : ℕ) (pos : 0<k) (early : k<F.length+1+slots F) :
    ((returnSites (device F) k).card:ℚ)=(slots F:ℚ)*2^n*ClauseProductMean.mean F (fun _=>1/2) := by
  rw [device,controlled_returns]
  simp_rw [fun a=>returns_short F a k pos early]
  push_cast
  rw [← Finset.mul_sum,uniform_violations,mul_assoc]

theorem short_trace (F : CNF (Fin n)) (k : ℕ) (pos : 0<k) (early : k<F.length+1+slots F) :
    powerTrace F k=(((slots F:ℚ)*2^n*ClauseProductMean.mean F (fun _=>1/2):ℚ):ℂ) := by
  rw [powerTrace,matrix_trace_returns]
  exact_mod_cast short_count F k pos early

theorem trace_zero (F : CNF (Fin n)) : powerTrace F 0=(2^n*D F:ℕ) := by
  rw [powerTrace,matrix_trace_returns]
  simp [returnSites,register_card]

theorem bank_short (n k : ℕ) (early : k<2*n+1+slots (unitBank n true)) :
    powerTrace (unitBank n true) k=powerTrace (unitBank n false) k := by
  by_cases zero : k=0
  · subst k
    simp only [trace_zero,D,states,bank_rows,bank_slots n false true]
  · have pos : 0<k := Nat.pos_of_ne_zero zero
    have intime (b : Bool) : k<(unitBank n b).length+1+slots (unitBank n b) := by
      simpa only [bank_rows,bank_slots n b true] using early
    rw [short_trace _ _ pos (intime true),short_trace _ _ pos (intime false),bank_mean,bank_mean,bank_slots n false true]

end PhysicalPnp.TourSwitchClauseRouter
